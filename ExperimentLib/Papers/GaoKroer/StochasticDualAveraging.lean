module

public import ExperimentLib.Economics.Market.Continuum.Existence
public import ExperimentLib.Economics.Market.Continuum.Fairness
public import ExperimentLib.Optimization.DualAveraging
public import ExperimentLib.Papers.GaoKroer.Subgradient
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Stochastic dual averaging for the reduced dual (Algorithm 2 and Theorem 9)

Items are numbered from zero: `θ 0, θ 1, …` are the samples and `β t` is the paper's `β^{t+1}`.

## Main definitions

* `box B`, `reg B`: the domain `∏ [B i, 1]` and the regularizer `Ψ β = -∑ i, B i log (β i)`.
* `IsSDA`: the iterates of Algorithm 2 along a sequence of items.
* `sdaStep`, `sdaState`: the explicit update, and the iterates it gives.
* `modulus B`, `secondMoment μ v`: the paper's `σ = min_i B_i` and `G² = E max_i v_i²`.

## Main results

* `isSDA_sdaState`, `IsSDA.eq_sdaState`: the algorithm is well defined, with the explicit update.
* `integral_sq_dist_le`, `integral_sq_dist_average_le`: the two mean square bounds of Theorem 9.

## References

* [gao2021infinite]
-/

open MeasureTheory ProbabilityTheory Finset ExperimentLib.Economics.Continuum
open ExperimentLib.Optimization
open scoped RealInnerProductSpace

@[expose] public section

namespace ExperimentLib.GaoKroer

/-! ### The algorithm -/

variable {n : ℕ} [NeZero n] {Θ : Type*} {v : Fin n → Θ → ℝ} {B β₁ : Fin n → ℝ}

/-- [The domain `∏ i, [B i, 1]` of the regularizer](goal). -/
def box (B : Fin n → ℝ) : Set (Fin n → ℝ) := {β | ∀ i, B i ≤ β i ∧ β i ≤ 1}

/-- [The regularizer](goal) `Ψ β = -∑ i, B i log (β i)`, on `box B`. -/
noncomputable def reg (B β : Fin n → ℝ) : ℝ := -∑ i, B i * Real.log (β i)

/-- [The average subgradient](goal) `ḡ^t = t⁻¹ ∑_{r < t} g^r`, with `g^r = subgrad v (β r) (θ r)`.
-/
noncomputable def avgGrad (v : Fin n → Θ → ℝ) (θ : ℕ → Θ) (β : ℕ → Fin n → ℝ) (t : ℕ)
    (i : Fin n) : ℝ := (t : ℝ)⁻¹ * ∑ r ∈ range t, subgrad v (β r) (θ r) i

/-- [Algorithm 2](goal): start anywhere in `box B`; after item `t`, move to a minimizer over `box B`
of `⟨ḡ, β⟩ + Ψ β`. -/
structure IsSDA (v : Fin n → Θ → ℝ) (B : Fin n → ℝ) (θ : ℕ → Θ) (β : ℕ → Fin n → ℝ) : Prop where
  mem : ∀ t, β t ∈ box B
  min : ∀ t, ∀ b ∈ box B, ∑ i, avgGrad v θ β (t + 1) i * β (t + 1) i + reg B (β (t + 1)) ≤
    ∑ i, avgGrad v θ β (t + 1) i * b i + reg B b

/-- [The averages follow the recursion of Algorithm 2](goal). -/
theorem avgGrad_succ (v : Fin n → Θ → ℝ) (θ : ℕ → Θ) (β : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    avgGrad v θ β (t + 1) i = t / ((t + 1 : ℕ) : ℝ) * avgGrad v θ β t i +
      1 / ((t + 1 : ℕ) : ℝ) * subgrad v (β t) (θ t) i := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [avgGrad]
  · have : (t : ℝ) ≠ 0 := by positivity
    simp only [avgGrad, sum_range_succ]
    push_cast
    field_simp

/-- [The explicit update](goal) `B i / min 1 (max (g i) (B i))`. It is the projection of `B i / g i`
to `[B i, 1]`, with `B i / 0` read as `+∞`. -/
noncomputable def sdaStep (B g : Fin n → ℝ) (i : Fin n) : ℝ := B i / min 1 (max (g i) (B i))

omit [NeZero n] in
/-- For [`g i > 0`](hyp:hg), [`sdaStep` is the printed projection of `B i / g i`](goal). -/
theorem sdaStep_eq_projection {g : Fin n → ℝ} {i : Fin n} (hB : 0 < B i) (hB1 : B i ≤ 1)
    (hg : 0 < g i) : sdaStep B g i = min (max (B i) (B i / g i)) 1 := by
  rw [sdaStep]
  rcases le_total (g i) (B i) with h | h
  · rw [max_eq_right h, min_eq_right hB1, div_self hB.ne',
      min_eq_right (le_max_of_le_right ((one_le_div hg).2 h))]
  · rw [max_eq_left h]
    have h1 : B i / g i ≤ 1 := (div_le_one hg).2 h
    rw [min_eq_left (max_le hB1 h1)]
    rcases le_total (g i) 1 with h2 | h2
    · rw [min_eq_right h2, max_eq_right (by rw [le_div_iff₀ hg]; nlinarith)]
    · rw [min_eq_left h2, div_one, max_eq_left (by rw [div_le_iff₀ hg]; nlinarith)]

omit [NeZero n] in
theorem le_one_of_sum (hB : ∀ i, 0 < B i) (hB1 : ∑ i, B i = 1) (i : Fin n) : B i ≤ 1 :=
  hB1 ▸ single_le_sum (fun j _ => (hB j).le) (mem_univ i)

omit [NeZero n] in
theorem sdaStep_mem (hB : ∀ i, 0 < B i) (hB1 : ∀ i, B i ≤ 1) (g : Fin n → ℝ) :
    sdaStep B g ∈ box B := fun i => by
  have h1 : B i ≤ min 1 (max (g i) (B i)) := le_min (hB1 i) (le_max_right _ _)
  have h0 := (hB i).trans_le h1
  exact ⟨by rw [sdaStep, le_div_iff₀ h0]; nlinarith [min_le_left 1 (max (g i) (B i)), hB i],
    (div_le_one h0).2 h1⟩

omit [NeZero n] in
/-- [The explicit update minimizes `⟨g, β⟩ + Ψ β` over the box](goal). -/
theorem sdaStep_min (hB : ∀ i, 0 < B i) (hB1 : ∀ i, B i ≤ 1) (g : Fin n → ℝ) {b : Fin n → ℝ}
    (hb : b ∈ box B) : ∑ i, g i * sdaStep B g i + reg B (sdaStep B g) ≤
      ∑ i, g i * b i + reg B b := by
  simp only [reg, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  set c := min 1 (max (g i) (B i)) with hc
  have h1 : B i ≤ c := le_min (hB1 i) (le_max_right _ _)
  have h0 := (hB i).trans_le h1
  have hs : sdaStep B g i = B i / c := rfl
  have hs0 : 0 < sdaStep B g i := div_pos (hB i) h0
  have hb0 : 0 < b i := (hB i).trans_le (hb i).1
  have hcs : c * sdaStep B g i = B i := by rw [hs, mul_div_cancel₀ _ h0.ne']
  have h2 : B i * (Real.log (b i) - Real.log (sdaStep B g i)) ≤ c * (b i - sdaStep B g i) := by
    rw [← Real.log_div hb0.ne' hs0.ne']
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb0 hs0)) (hB i).le
    refine h3.trans (le_of_eq ?_)
    rw [← hcs]
    field_simp
  have h4 : c * (b i - sdaStep B g i) ≤ g i * (b i - sdaStep B g i) := by
    have hm := sdaStep_mem hB hB1 g i
    rcases le_total (g i) (B i) with h | h
    · have e : c = B i := by rw [hc, max_eq_right h, min_eq_right (hB1 i)]
      have e2 : sdaStep B g i = 1 := by rw [hs, e, div_self (hB i).ne']
      rw [e, e2]
      nlinarith [(hb i).2]
    · rcases le_total (g i) 1 with h' | h'
      · rw [hc, max_eq_left h, min_eq_right h']
      · have e : c = 1 := by rw [hc, max_eq_left h, min_eq_left h']
        have e2 : sdaStep B g i = B i := by rw [hs, e, div_one]
        rw [e, e2]
        nlinarith [(hb i).1]
  linarith

/-! ### Strong convexity and uniqueness of the step -/

theorem strongConvexOn_neg_log : StrongConvexOn (Set.Ioc (0 : ℝ) 1) 1 fun x => -Real.log x := by
  rw [strongConvexOn_iff_convex]
  have hd {x : ℝ} (hx : x ≠ 0) :
      HasDerivAt (fun x : ℝ => -Real.log x - 1 / 2 * ‖x‖ ^ 2) (-x⁻¹ - x) x := by
    simp only [Real.norm_eq_abs, sq_abs]
    exact ((Real.hasDerivAt_log hx).neg.sub ((hasDerivAt_pow 2 x).const_mul (1 / 2))).congr_deriv
      (by simp)
  refine MonotoneOn.convexOn_of_deriv (convex_Ioc _ _)
    (fun x hx => (hd hx.1.ne').continuousAt.continuousWithinAt) (fun x hx => ?_) ?_
  · rw [interior_Ioc] at hx
    exact (hd hx.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro x hx y hy hxy
    rw [(hd hx.1.ne').deriv, (hd hy.1.ne').deriv]
    have h1 : x⁻¹ - y⁻¹ = (y - x) * (x * y)⁻¹ := by
      have := hx.1.ne'; have := hy.1.ne'
      field_simp
    have h2 : 1 ≤ (x * y)⁻¹ := (one_le_inv₀ (mul_pos hx.1 hy.1)).2 (by nlinarith [hx.1, hx.2, hy.2])
    nlinarith

/-- The box and the regularizer in Euclidean space. -/
def ebox (B : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {b | b.ofLp ∈ box B}

/-- [The strong convexity modulus `σ = min_i B i`](goal). -/
noncomputable def modulus (B : Fin n → ℝ) : ℝ := univ.inf' univ_nonempty B

omit [NeZero n] in
theorem strongConvexOn_reg {σ : ℝ} (hB : ∀ i, 0 < B i) (hσ : ∀ i, σ ≤ B i) :
    StrongConvexOn (ebox B) σ fun b : EuclideanSpace ℝ (Fin n) => reg B b.ofLp := by
  have hI {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ebox B) (i) : x i ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨(hB i).trans_le (hx i).1, (hx i).2⟩
  refine ⟨fun x hx y hy a b ha hb hab i => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · exact convex_Icc (B i) 1 (hx i) (hy i) ha hb hab
  · have key (i : Fin n) := mul_le_mul_of_nonneg_left
      (strongConvexOn_neg_log.2 (hI hx i) (hI hy i) ha hb hab) (hB i).le
    have h2 (i : Fin n) : a * b * (σ / 2 * (x i - y i) ^ 2) ≤
        B i * (a * b * (1 / 2 * (x i - y i) ^ 2)) := by
      have := mul_le_mul_of_nonneg_right (hσ i)
        (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i)))
      linarith
    have h3 := sum_le_sum fun i (_ : i ∈ univ) => (key i).trans
      (sub_le_sub_left (h2 i) (B i * (a * -Real.log (x i) + b * -Real.log (y i))) |>.trans' (by
        simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]; exact le_of_eq (by ring)))
    simp only [reg, smul_eq_mul, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    simp only [smul_eq_mul, sum_sub_distrib, ← mul_sum] at h3
    simp only [mul_neg, sum_neg_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
      sum_add_distrib] at h3 ⊢
    have h4 (r : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
        ∑ i, B i * (r * Real.log (w i)) = r * ∑ i, B i * Real.log (w i) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h4, h4] at h3
    linarith

theorem modulus_le (B : Fin n → ℝ) (i : Fin n) : modulus B ≤ B i := inf'_le _ (mem_univ i)

theorem modulus_pos (hB : ∀ i, 0 < B i) : 0 < modulus B :=
  (lt_inf'_iff _).2 fun i _ => hB i

omit [NeZero n] in
theorem inner_toLp_eq (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

/-- Algorithm 2 is dual averaging in Euclidean space. -/
theorem IsSDA.isDualAveraging {θ : ℕ → Θ} {β : ℕ → Fin n → ℝ} (h : IsSDA v B θ β) :
    IsDualAveraging (ebox B) (fun b => reg B b.ofLp)
      (fun t => WithLp.toLp 2 (subgrad v (β t) (θ t))) fun t => WithLp.toLp 2 (β t) := by
  refine ⟨h.mem, fun t b hb => ?_⟩
  have e (b : EuclideanSpace ℝ (Fin n)) : ⟪((t : ℝ) + 1)⁻¹ • ∑ r ∈ range (t + 1),
      WithLp.toLp 2 (subgrad v (β r) (θ r)), b⟫ = ∑ i, avgGrad v θ β (t + 1) i * b i := by
    rw [inner_smul_left, sum_inner]
    simp only [inner_toLp_eq, avgGrad, conj_trivial]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]
    push_cast
    ring
  have := h.min t b.ofLp hb
  simp only [Set.mem_ofPred_eq, e]
  exact this

/-- [The minimizer of `⟨g, β⟩ + Ψ β` over the box is unique: it is `sdaStep B g`](goal). -/
theorem eq_sdaStep (hB : ∀ i, 0 < B i) (hB1 : ∀ i, B i ≤ 1) {g β : Fin n → ℝ} (hβ : β ∈ box B)
    (hmin : ∀ b ∈ box B, ∑ i, g i * β i + reg B β ≤ ∑ i, g i * b i + reg B b) :
    β = sdaStep B g := by
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun b => ∑ i, g i * b i + reg B b.ofLp with hF
  have hsc : StrongConvexOn (ebox B) (modulus B) F := by
    have h0 := strongConvexOn_reg hB (modulus_le B)
    refine ⟨h0.1, fun x hx y hy a b ha hb hab => ?_⟩
    have := h0.2 hx hy ha hb hab
    have e : ∑ i, g i * (a • x + b • y) i = a * ∑ i, g i * x i + b * ∑ i, g i * y i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun i _ => by ring
    simp only [hF, e, smul_eq_mul] at this ⊢
    linarith
  have h1 := _root_.Optimization.le_of_isMinOn_strongConvexOn hsc
    (xStar := WithLp.toLp 2 β) (x := WithLp.toLp 2 (sdaStep B g)) hβ (fun b hb => hmin b.ofLp hb)
    (sdaStep_mem hB hB1 g)
  have h2 : F (WithLp.toLp 2 (sdaStep B g)) ≤ F (WithLp.toLp 2 β) := sdaStep_min hB hB1 g hβ
  have h3 : ‖WithLp.toLp 2 (sdaStep B g) - WithLp.toLp 2 β‖ ^ 2 ≤ 0 := by
    have := modulus_pos hB
    by_contra h
    push Not at h
    have := mul_pos (half_pos this) h
    linarith
  have h4 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  exact (congrArg WithLp.ofLp (sub_eq_zero.1 h4)).symm

/-- The iterates with the explicit update, together with the running sum of subgradients. -/
noncomputable def sdaState (v : Fin n → Θ → ℝ) (B β₁ : Fin n → ℝ) (θ : ℕ → Θ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (0, β₁)
  | t + 1 =>
    let S := (sdaState v B β₁ θ t).1 + subgrad v (sdaState v B β₁ θ t).2 (θ t)
    (S, sdaStep B fun i => ((t + 1 : ℕ) : ℝ)⁻¹ * S i)

theorem sdaState_fst (θ : ℕ → Θ) (t : ℕ) : (sdaState v B β₁ θ t).1 =
    ∑ r ∈ range t, subgrad v (sdaState v B β₁ θ r).2 (θ r) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sum_range_succ, ← ih]; rfl

theorem sdaState_snd_succ (θ : ℕ → Θ) (t : ℕ) : (sdaState v B β₁ θ (t + 1)).2 =
    sdaStep B (avgGrad v θ (fun r => (sdaState v B β₁ θ r).2) (t + 1)) := by
  change sdaStep B (fun i => _ * (sdaState v B β₁ θ (t + 1)).1 i) = _
  rw [sdaState_fst]
  congr 1
  ext i
  simp [avgGrad]

/-- [Algorithm 2 can be run from any start in the box](goal). -/
theorem isSDA_sdaState (hB : ∀ i, 0 < B i) (hB1 : ∀ i, B i ≤ 1) (h₁ : β₁ ∈ box B) (θ : ℕ → Θ) :
    IsSDA v B θ fun t => (sdaState v B β₁ θ t).2 := by
  refine ⟨fun t => ?_, fun t b hb => ?_⟩
  · cases t with
    | zero => exact h₁
    | succ t => rw [sdaState_snd_succ]; exact sdaStep_mem hB hB1 _
  · rw [sdaState_snd_succ]
    exact sdaStep_min hB hB1 _ hb

/-- [Algorithm 2 has only one run from each start, given by the explicit update](goal). -/
theorem IsSDA.eq_sdaState {θ : ℕ → Θ} {β : ℕ → Fin n → ℝ} (h : IsSDA v B θ β)
    (hB : ∀ i, 0 < B i) (hB1 : ∀ i, B i ≤ 1) (t : ℕ) : β t = (sdaState v B (β 0) θ t).2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [sdaState_snd_succ, eq_sdaStep hB hB1 (h.mem _) (h.min t)]
      congr 1
      ext i
      simp only [avgGrad]
      congr 1
      exact sum_congr rfl fun r hr => by rw [← ih r (mem_range.1 hr)]

/-! ### Bounds on the regularizer and the subgradient -/

omit [NeZero n] in
theorem reg_nonneg (hB : ∀ i, 0 < B i) {b : Fin n → ℝ} (hb : b ∈ box B) : 0 ≤ reg B b := by
  rw [reg, ← sum_neg_distrib]
  refine sum_nonneg fun i _ => ?_
  have := Real.log_nonpos ((hB i).le.trans (hb i).1) (hb i).2
  nlinarith [hB i]

theorem reg_le (hB : ∀ i, 0 < B i) (hB1 : ∑ i, B i = 1) {b : Fin n → ℝ} (hb : b ∈ box B) :
    reg B b ≤ -Real.log (modulus B) := by
  have h : ∑ i, B i * Real.log (modulus B) ≤ ∑ i, B i * Real.log (b i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (modulus_pos hB) ((modulus_le B i).trans (hb i).1)) (hB i).le
  rw [← sum_mul, hB1, one_mul] at h
  rw [reg]
  linarith

/-- The largest squared value of an item. -/
noncomputable def maxSq (v : Fin n → Θ → ℝ) (θ : Θ) : ℝ :=
  univ.sup' univ_nonempty fun i => v i θ ^ 2

theorem le_maxSq (v : Fin n → Θ → ℝ) (i : Fin n) (θ : Θ) : v i θ ^ 2 ≤ maxSq v θ :=
  le_sup' (fun i => v i θ ^ 2) (mem_univ i)

theorem abs_subgrad_le (v : Fin n → Θ → ℝ) (β : Fin n → ℝ) (θ : Θ) (i : Fin n) :
    |subgrad v β θ i| ≤ |v i θ| := by
  rw [subgrad]
  split
  · exact le_rfl
  · simp

theorem norm_sq_subgrad (v : Fin n → Θ → ℝ) (β : Fin n → ℝ) (θ : Θ) :
    ‖WithLp.toLp 2 (subgrad v β θ)‖ ^ 2 = v (winner fun j => β j * v j θ) θ ^ 2 := by
  have := sum_subgrad_mul v β (subgrad v β θ) θ
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sq] at this ⊢
  rw [this]
  simp [subgrad]

omit [NeZero n] in
theorem abs_sub_le_one (hB : ∀ i, 0 < B i) {a b : Fin n → ℝ} (ha : a ∈ box B) (hb : b ∈ box B)
    (i : Fin n) : |a i - b i| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hB i, (ha i).1, (ha i).2, (hb i).1, (hb i).2]

/-! ### Measurability and independence -/

variable [MeasurableSpace Θ]

theorem measurable_subgrad (hv : ∀ i, Measurable (v i)) (i : Fin n) :
    Measurable fun z : (Fin n → ℝ) × Θ => subgrad v z.1 z.2 i := by
  have h1 : Measurable fun z : (Fin n → ℝ) × Θ => winner fun j => z.1 j * v j z.2 :=
    measurable_winner.comp (Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_fst).mul ((hv j).comp measurable_snd))
  exact Measurable.ite (h1 (measurableSet_singleton i)) ((hv i).comp measurable_snd)
    measurable_const

omit [NeZero n] in
theorem measurable_sdaStep (B : Fin n → ℝ) : Measurable (sdaStep B) :=
  Measurable.of_eval fun i => measurable_const.div
    (measurable_const.min ((measurable_pi_apply i).max measurable_const))

omit [NeZero n] in
theorem measurable_reg (B : Fin n → ℝ) : Measurable (reg B) :=
  (Finset.measurable_sum _ fun i _ =>
    (Real.measurable_log.comp (measurable_pi_apply i)).const_mul (B i)).neg

theorem measurable_maxSq (hv : ∀ i, Measurable (v i)) : Measurable (maxSq v) := by
  have : maxSq v = univ.sup' univ_nonempty fun i θ => v i θ ^ 2 := by
    ext θ; simp [maxSq, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ fun i _ => (hv i).pow_const 2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {θ : ℕ → Ω → Θ}

omit [NeZero n] in
theorem measurable_prodMk_sdaStep {α : Type*} {m : MeasurableSpace α} {S : α → Fin n → ℝ}
    (hS : Measurable S) (c : ℝ) : Measurable fun a => (S a, sdaStep B fun i => c * S a i) :=
  hS.prodMk ((measurable_sdaStep B).comp
    (Measurable.of_eval fun i => ((measurable_pi_apply i).comp hS).const_mul c))

theorem measurable_add_subgrad (hv : ∀ i, Measurable (v i)) {α : Type*} {m : MeasurableSpace α}
    {S b : α → Fin n → ℝ} {f : α → Θ} (hS : Measurable S) (hb : Measurable b)
    (hf : Measurable f) : Measurable fun a => S a + subgrad v (b a) (f a) := by
  have h1 (i : Fin n) : Measurable fun a => S a i := (measurable_pi_apply i).comp hS
  have h2 (i : Fin n) : Measurable fun a => subgrad v (b a) (f a) i := by
    have h := measurable_subgrad hv i
    generalize subgrad v = F at h ⊢
    exact h.comp (hb.prodMk hf)
  generalize subgrad v = F at h2 ⊢
  exact Measurable.of_eval fun i => (h1 i).add (h2 i)

omit mΩ in
/-- The iterate `t` depends only on the first `t` items. -/
theorem measurable_sdaState (hv : ∀ i, Measurable (v i)) (t : ℕ) :
    Measurable[⨆ r ∈ Set.Iio t, MeasurableSpace.comap (θ r) inferInstance]
      fun ω => sdaState v B β₁ (θ · ω) t := by
  induction t with
  | zero => exact @measurable_const _ _ _ (_) _
  | succ t ih =>
    set m := ⨆ r ∈ Set.Iio (t + 1), MeasurableSpace.comap (θ r) inferInstance with hm
    have h1 : Measurable[m] fun ω => sdaState v B β₁ (θ · ω) t :=
      ih.mono (biSup_mono fun r hr => lt_trans hr (Nat.lt_succ_self t)) le_rfl
    have h2 : Measurable[m] (θ t) :=
      Measurable.mono (comap_measurable (θ t))
        (le_biSup (fun r => MeasurableSpace.comap (θ r) inferInstance)
          (show t ∈ Set.Iio (t + 1) from Nat.lt_succ_self t)) le_rfl
    exact measurable_prodMk_sdaStep (measurable_add_subgrad hv (measurable_fst.comp h1)
      (measurable_snd.comp h1) h2) _

variable {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Θ} {β : ℕ → Ω → Fin n → ℝ}

omit [IsProbabilityMeasure P] in
/-- [The iterate `β t` is independent of the item `θ t`](goal). -/
theorem indepFun_iterate (hv : ∀ i, Measurable (v i)) (hθ : ∀ t, Measurable (θ t))
    (hind : iIndepFun θ P) (hβ : ∀ t ω, β t ω = (sdaState v B β₁ (θ · ω) t).2) (t : ℕ) :
    Measurable (β t) ∧ β t ⟂ᵢ[P] θ t := by
  have hle (r : ℕ) : MeasurableSpace.comap (θ r) inferInstance ≤ mΩ := (hθ r).comap_le
  have hm : Measurable[⨆ r ∈ Set.Iio t, MeasurableSpace.comap (θ r) inferInstance] (β t) := by
    rw [show β t = fun ω => (sdaState v B β₁ (θ · ω) t).2 from funext (hβ t)]
    exact measurable_snd.comp (measurable_sdaState hv t)
  refine ⟨hm.mono (iSup₂_le fun r _ => hle r) le_rfl, ?_⟩
  have h := indep_iSup_of_disjoint hle hind
    (show Disjoint (Set.Iio t) {t} from Set.disjoint_singleton_right.2 (lt_irrefl t))
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h (by simp)) hm.comap_le

omit [NeZero n] in
/-- If `K b θ` has nonnegative mean over `θ` for each `b` in a set, the mean of `K X Y` is
nonnegative for `X` in that set, independent of `Y`. -/
theorem integral_nonneg_of_indep {X : Ω → Fin n → ℝ} {Y : Ω → Θ} {K : (Fin n → ℝ) × Θ → ℝ}
    {S : Set (Fin n → ℝ)} (hX : Measurable X) (hY : MeasurePreserving Y P μ) (hXY : X ⟂ᵢ[P] Y)
    (hXS : ∀ ω, X ω ∈ S) (hK : Measurable K) (hKi : Integrable (fun ω => K (X ω, Y ω)) P)
    (h0 : ∀ b ∈ S, 0 ≤ ∫ θ, K (b, θ) ∂μ) : 0 ≤ ∫ ω, K (X ω, Y ω) ∂P := by
  have hp : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY.measurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
    hY.measurable.aemeasurable).1 hXY
  have : IsProbabilityMeasure μ := hY.map_eq ▸ (Measure.isProbabilityMeasure_map_iff
    hY.measurable.aemeasurable).2 inferInstance
  have hi := (integrable_map_measure hK.aestronglyMeasurable hp.aemeasurable).2 hKi
  rw [← integral_map hp.aemeasurable hK.aestronglyMeasurable (f := K)]
  rw [hmap, hY.map_eq] at hi ⊢
  rw [integral_prod _ hi]
  have hm : StronglyMeasurable fun b => ∫ θ, K (b, θ) ∂μ :=
    hK.stronglyMeasurable.integral_prod_right'
  rw [integral_map hX.aemeasurable hm.aestronglyMeasurable]
  exact integral_nonneg fun ω => h0 _ (hXS ω)

/-! ### Theorem 9 -/

/-- [The paper's `G² = E max_i v_i(θ)²`](goal). -/
noncomputable def secondMoment (μ : Measure Θ) (v : Fin n → Θ → ℝ) : ℝ := ∫ θ, maxSq v θ ∂μ

theorem integrable_maxSq (hv : ∀ i, Measurable (v i)) (hv2 : ∀ i, MemLp (v i) 2 μ) :
    Integrable (maxSq v) μ := by
  refine Integrable.mono' (g := fun θ => ∑ i, v i θ ^ 2)
    (integrable_finsetSum _ fun i _ => (hv2 i).integrable_sq)
    (measurable_maxSq hv).aestronglyMeasurable (.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((sq_nonneg _).trans (le_maxSq v 0 θ))]
  exact sup'_le _ _ fun i _ => single_le_sum (f := fun i => v i θ ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)

theorem one_le_secondMoment [IsProbabilityMeasure μ] (hv : ∀ i, Measurable (v i))
    (hv2 : ∀ i, MemLp (v i) 2 μ) (hv1 : ∀ i, ∫ θ, v i θ ∂μ = 1) : 1 ≤ secondMoment μ v := by
  have hi := (hv2 0).integrable one_le_two
  have : ∫ θ, (2 * v 0 θ - 1) ∂μ ≤ secondMoment μ v :=
    integral_mono ((hi.const_mul 2).sub (integrable_const _)) (integrable_maxSq hv hv2)
      fun θ => by nlinarith [le_maxSq v 0 θ, sq_nonneg (v 0 θ - 1)]
  rw [integral_sub (hi.const_mul 2) (integrable_const _), integral_const_mul, hv1] at this
  simp at this
  linarith

/-- The regret terms at a point of the box have nonnegative mean, because `βs` is optimal. -/
theorem integral_regret_nonneg [IsProbabilityMeasure μ] {βs b : Fin n → ℝ} {p : Θ → ℝ}
    (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) (hd : IsDualOptimal μ v B p βs)
    (hb : b ∈ box B) :
    0 ≤ ∫ θ, (∑ i, subgrad v b θ i * (b i - βs i) + reg B b - reg B βs) ∂μ := by
  have hi (i) := (integrable_subgrad hv.integrable b i).mul_const (b i - βs i)
  have hs := integrable_finsetSum univ fun i _ => hi i
  have e : ∫ θ, (∑ i, subgrad v b θ i * (b i - βs i) + reg B b - reg B βs) ∂μ =
      ∑ i, (∫ θ, subgrad v b θ i ∂μ) * (b i - βs i) + reg B b - reg B βs := by
    have h1 := integral_sub (μ := μ) (hs.add (integrable_const (reg B b)))
      (integrable_const (reg B βs))
    have h2 := integral_add (μ := μ) hs (integrable_const (reg B b))
    rw [integral_finsetSum _ fun i _ => hi i] at h2
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2]
    simp [integral_mul_const]
  rw [e]
  have h1 := add_sum_integral_subgrad_le hv.integrable b βs
  have hb0 (i) : 0 < b i := (hB i).trans_le (hb i).1
  have h2 := hd.min _ _ (isDualFeasible_maxPrice hv.integrable hv.nonneg fun i => (hb0 i).le) hb0
  have h3 : ∫ θ, maxPrice v βs θ ∂μ ≤ ∫ θ, p θ ∂μ :=
    integral_mono_ae (integrable_maxPrice hv.integrable) hd.feasible.price_int (by
      filter_upwards [ae_all_iff.2 hd.feasible.le] with θ h using maxPrice_le h)
  simp only [dualObj] at h2
  have h4 : ∑ i, (∫ θ, subgrad v b θ i ∂μ) * (βs i - b i) =
      -∑ i, (∫ θ, subgrad v b θ i ∂μ) * (b i - βs i) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h4] at h1
  simp only [reg]
  linarith

/-- [The optimal multipliers lie in the box](goal), under the normalizations (Lemma 4). -/
theorem dual_mem_box [IsProbabilityMeasure μ] {βs : Fin n → ℝ} {p : Θ → ℝ}
    (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) (hB1 : ∑ i, B i = 1)
    (hv1 : ∀ i, ∫ θ, v i θ ∂μ = 1) (hd : IsDualOptimal μ v B p βs) : βs ∈ box B := by
  obtain ⟨x, q, h⟩ := exists_isEquilibrium hv hB
  rw [(((isEquilibrium_iff_isOptimal hv hB).1 h).1.dual_unique hd hv hB).1]
  exact fun i => ((h.bounds hv hB hB1 hv1).2 i).2.2

theorem harmonic_add_two_le (k : ℕ) :
    (2 + (harmonic k : ℝ)) / ((k : ℝ) + 1) ≤ (6 + Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    norm_num
    linarith
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 := harmonic_le_one_add_log k
    have h2 : Real.log k ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (k : ℝ) + 2 by linarith),
      mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)]

/-- The assumptions of Theorem 9: the normalized market, square integrable values with measurable
representatives, i.i.d. items with law `μ`, a run of Algorithm 2 for every outcome from a fixed
start, and a dual solution `(p, βs)`. -/
structure SDASetting (P : Measure Ω) (μ : Measure Θ) (v : Fin n → Θ → ℝ) (B : Fin n → ℝ)
    (θ : ℕ → Ω → Θ) (β : ℕ → Ω → Fin n → ℝ) (p : Θ → ℝ) (βs : Fin n → ℝ) : Prop where
  budget_pos : ∀ i, 0 < B i
  budget_sum : ∑ i, B i = 1
  value_meas : ∀ i, Measurable (v i)
  value_nonneg : ∀ i, ∀ᵐ x ∂μ, 0 ≤ v i x
  value_sq : ∀ i, MemLp (v i) 2 μ
  value_one : ∀ i, ∫ x, v i x ∂μ = 1
  item_law : ∀ t, MeasurePreserving (θ t) P μ
  item_indep : iIndepFun θ P
  start : ∃ β₁, ∀ ω, β 0 ω = β₁
  run : ∀ ω, IsSDA v B (θ · ω) (β · ω)
  dual : IsDualOptimal μ v B p βs

variable {p : Θ → ℝ} {βs : Fin n → ℝ}

theorem SDASetting.isProbabilityMeasure (h : SDASetting P μ v B θ β p βs) :
    IsProbabilityMeasure μ :=
  (h.item_law 0).map_eq ▸ (Measure.isProbabilityMeasure_map_iff
    (h.item_law 0).measurable.aemeasurable).2 inferInstance

theorem SDASetting.isValuations (h : SDASetting P μ v B θ β p βs) : IsValuations μ v := by
  have := h.isProbabilityMeasure
  exact ⟨fun i => (h.value_sq i).integrable one_le_two, h.value_nonneg,
    fun i => by rw [h.value_one]; exact one_pos⟩

theorem SDASetting.mem_box (h : SDASetting P μ v B θ β p βs) : βs ∈ box B := by
  have := h.isProbabilityMeasure
  exact dual_mem_box h.isValuations h.budget_pos h.budget_sum h.value_one h.dual

omit [IsProbabilityMeasure P] in
theorem SDASetting.iterate (h : SDASetting P μ v B θ β p βs) (t : ℕ) :
    Measurable (β t) ∧ β t ⟂ᵢ[P] θ t := by
  obtain ⟨β₁, h1⟩ := h.start
  exact indepFun_iterate h.value_meas (fun t => (h.item_law t).measurable) h.item_indep
    (β₁ := β₁) (B := B) (fun t ω => by
      rw [← h1 ω]
      exact (h.run ω).eq_sdaState h.budget_pos (le_one_of_sum h.budget_pos h.budget_sum) t) t

/-- The squared distance to `βs`. -/
noncomputable def sqDist (b βs : Fin n → ℝ) : ℝ := ∑ i, (b i - βs i) ^ 2

omit [NeZero n] in
theorem sqDist_le (hB : ∀ i, 0 < B i) {a b : Fin n → ℝ} (ha : a ∈ box B) (hb : b ∈ box B) :
    sqDist a b ≤ n := by
  refine (sum_le_card_nsmul univ _ 1 fun i _ => ?_).trans (by simp)
  exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_one hB ha hb i)

theorem SDASetting.integrable_sqDist (h : SDASetting P μ v B θ β p βs) (t : ℕ) :
    Integrable (fun ω => sqDist (β t ω) βs) P := by
  have hm : Measurable fun ω => sqDist (β t ω) βs := Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp (h.iterate t).1).sub_const (βs i)).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun i _ => sq_nonneg _)]
  exact sqDist_le h.budget_pos ((h.run ω).mem t) h.mem_box

/-- **Theorem 9, the iterates.** [`E ‖β^t - β*‖² ≤ (6 + log t) / t · G² / σ²` for every
`t ≥ 1`](goal), where `σ = min_i B_i` and `G² = E max_i v_i²`; `β (t - 1)` is the paper's `β^t`. -/
theorem integral_sq_dist_le (h : SDASetting P μ v B θ β p βs) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, sqDist (β (t - 1) ω) βs ∂P ≤
      (6 + Real.log t) / t * (secondMoment μ v / modulus B ^ 2) := by
  have := h.isProbabilityMeasure
  have hσ := modulus_pos h.budget_pos
  have hBle := le_one_of_sum h.budget_pos h.budget_sum
  have hσ1 : modulus B ≤ 1 := (modulus_le B 0).trans (hBle 0)
  have hG := one_le_secondMoment h.value_meas h.value_sq h.value_one
  have hmem := h.mem_box
  set G2 := secondMoment μ v with hG2
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  cases t with
  | zero =>
    have h1 : ∫ ω, sqDist (β 0 ω) βs ∂P ≤ n := by
      refine (integral_mono (h.integrable_sqDist 0) (integrable_const (n : ℝ)) fun ω =>
        sqDist_le h.budget_pos ((h.run ω).mem 0) hmem).trans (by simp)
    have h2 : (n : ℝ) * modulus B ≤ 1 := by
      have := card_nsmul_le_sum univ B _ fun i _ => modulus_le B i
      rw [h.budget_sum] at this
      simpa using this
    have h3 : (n : ℝ) ≤ 1 / modulus B ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h4 : 1 / modulus B ^ 2 ≤ G2 / modulus B ^ 2 := by gcongr
    have h5 : 0 ≤ G2 / modulus B ^ 2 := by positivity
    norm_num
    linarith
  | succ k =>
    -- gradients in Euclidean space
    have hMi : ∀ s, Integrable (fun ω => maxSq v (θ s ω)) P := fun s =>
      ((h.item_law s).integrable_comp (measurable_maxSq h.value_meas).aestronglyMeasurable).2
        (integrable_maxSq h.value_meas h.value_sq)
    have hMe (s) : ∫ ω, maxSq v (θ s ω) ∂P = G2 := by
      rw [hG2, secondMoment, ← (h.item_law s).map_eq,
        integral_map (h.item_law s).measurable.aemeasurable
          (measurable_maxSq h.value_meas).aestronglyMeasurable]
    have hgm (s) : Measurable fun ω => ‖WithLp.toLp 2 (subgrad v (β s ω) (θ s ω))‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      exact Finset.measurable_sum _ fun i _ => ((measurable_subgrad h.value_meas i).comp
        ((h.iterate s).1.prodMk (h.item_law s).measurable)).pow_const 2
    have hgle (s ω) : ‖WithLp.toLp 2 (subgrad v (β s ω) (θ s ω))‖ ^ 2 ≤ maxSq v (θ s ω) := by
      rw [norm_sq_subgrad]; exact le_maxSq _ _ _
    have hgi (s) : Integrable (fun ω => ‖WithLp.toLp 2 (subgrad v (β s ω) (θ s ω))‖ ^ 2) P :=
      (hMi s).mono' (hgm s).aestronglyMeasurable (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hgle s ω)
    -- the regret terms
    set K : (Fin n → ℝ) × Θ → ℝ := fun z =>
      ∑ i, subgrad v z.1 z.2 i * (z.1 i - βs i) + reg B z.1 - reg B βs with hK
    have hKm : Measurable K :=
      ((Finset.measurable_sum _ fun i _ => (measurable_subgrad h.value_meas i).mul
        (((measurable_pi_apply i).comp measurable_fst).sub_const _)).add
        ((measurable_reg B).comp measurable_fst)).sub_const _
    have hKi (s) : Integrable (fun ω => K (β s ω, θ s ω)) P := by
      have hvi (i) : Integrable (fun ω => |v i (θ s ω)|) P :=
        (((h.item_law s).integrable_comp (h.value_meas i).aestronglyMeasurable).2
          (h.isValuations.integrable i)).abs
      refine ((integrable_finsetSum univ fun i _ => hvi i).add
        (integrable_const (-Real.log (modulus B)))).mono'
        (hKm.comp ((h.iterate s).1.prodMk (h.item_law s).measurable)).aestronglyMeasurable
        (.of_forall fun ω => ?_)
      have hb := (h.run ω).mem s
      have h1 : |∑ i, subgrad v (β s ω) (θ s ω) i * (β s ω i - βs i)| ≤ ∑ i, |v i (θ s ω)| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact (mul_le_mul (abs_subgrad_le _ _ _ _) (abs_sub_le_one h.budget_pos hb hmem i)
          (abs_nonneg _) (abs_nonneg _)).trans (mul_one _).le
      have h2 := reg_nonneg h.budget_pos hb
      have h3 := reg_nonneg h.budget_pos hmem
      have h4 := reg_le h.budget_pos h.budget_sum hb
      have h5 := reg_le h.budget_pos h.budget_sum hmem
      have h6 := abs_le.1 h1
      simp only [hK, Real.norm_eq_abs, Pi.add_apply, abs_le]
      constructor <;> linarith [h6.1, h6.2]
    have hinner (s ω) : ⟪WithLp.toLp 2 (subgrad v (β s ω) (θ s ω)),
        WithLp.toLp 2 (β s ω) - WithLp.toLp 2 βs⟫ + reg B (β s ω) - reg B βs =
        K (β s ω, θ s ω) := by
      rw [inner_toLp_eq]; rfl
    have hdist (s ω) : ‖(WithLp.toLp 2 (β s ω) : EuclideanSpace ℝ (Fin n)) -
        WithLp.toLp 2 βs‖ ^ 2 = sqDist (β s ω) βs := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have key := integral_norm_sq_sub_le (P := P) (k := k) (G := G2)
      (R := fun ω => (1 + maxSq v (θ 0 ω)) / 2 - Real.log (modulus B))
      (g := fun s ω => WithLp.toLp 2 (subgrad v (β s ω) (θ s ω)))
      (β := fun s ω => WithLp.toLp 2 (β s ω)) (fun ω => (h.run ω).isDualAveraging)
      (strongConvexOn_reg h.budget_pos (modulus_le B)) hσ (b := WithLp.toLp 2 βs) hmem
      (by simpa only [hdist] using h.integrable_sqDist (k + 1))
      (fun s => by simpa only [hinner] using hKi (s + 1))
      (fun s => by
        simp only [hinner]
        exact integral_nonneg_of_indep (S := box B) (h.iterate (s + 1)).1 (h.item_law (s + 1))
          (h.iterate (s + 1)).2 (fun ω => (h.run ω).mem _) hKm (hKi _)
          fun b hb => integral_regret_nonneg h.isValuations h.budget_pos h.dual hb)
      (fun s => hgi (s + 1))
      (fun s => (integral_mono (hgi _) (hMi _) fun ω => hgle _ ω).trans (hMe _).le)
      ((((integrable_const _).add (hMi 0)).div_const 2).sub (integrable_const _))
      (fun ω => by
        have h2 := reg_nonneg h.budget_pos ((h.run ω).mem (k + 1))
        have h5 := reg_le h.budget_pos h.budget_sum hmem
        have h1 : ⟪WithLp.toLp 2 (subgrad v (β 0 ω) (θ 0 ω)),
            WithLp.toLp 2 βs - WithLp.toLp 2 (β 1 ω)⟫ ≤ (1 + maxSq v (θ 0 ω)) / 2 := by
          rw [inner_toLp_eq]
          change ∑ i, subgrad v (β 0 ω) (θ 0 ω) i * (βs i - β 1 ω i) ≤ _
          rw [sum_subgrad_mul v (β 0 ω) (fun i => βs i - β 1 ω i)]
          set w := winner fun j => β 0 ω j * v j (θ 0 ω)
          have h6 := abs_sub_le_one h.budget_pos hmem ((h.run ω).mem 1) w
          have h7 := le_maxSq v w (θ 0 ω)
          have h8 : (βs w - β 1 ω w) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h6
          nlinarith [sq_nonneg (v w (θ 0 ω) - (βs w - β 1 ω w))]
        change _ + reg B βs - reg B (β (k + 1) ω) ≤ _
        linarith)
    simp only [hdist] at key
    have hR : ∫ ω, ((1 + maxSq v (θ 0 ω)) / 2 - Real.log (modulus B)) ∂P =
        (1 + G2) / 2 - Real.log (modulus B) := by
      have h1 := integral_sub (((integrable_const (μ := P) (1 : ℝ)).add (hMi 0)).div_const 2)
        (integrable_const (Real.log (modulus B)))
      have h2 := integral_add (integrable_const (μ := P) (1 : ℝ)) (hMi 0)
      simp only [Pi.add_apply] at h1 h2
      rw [h1, integral_div, h2, hMe]
      simp
    rw [hR] at key
    have hlog : -(modulus B * Real.log (modulus B)) ≤ 1 - modulus B := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hσ)
      rw [Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hσ.le
      rw [mul_sub, mul_inv_cancel₀ hσ.ne'] at h2
      linarith
    set I := ∫ ω, sqDist (β (k + 1) ω) βs ∂P
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hH : (0 : ℝ) ≤ harmonic k := by exact_mod_cast Finset.sum_nonneg fun i _ => by positivity
    have h1 : I ≤ (2 + (harmonic k : ℝ)) / ((k : ℝ) + 1) * (G2 / modulus B ^ 2) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * modulus B by positivity)
      have h3 : 2 * modulus B * (G2 / (2 * modulus B) * (harmonic k : ℝ)) = G2 * harmonic k := by
        field_simp
      have h4 : modulus B * (1 + G2) - 2 * (modulus B * Real.log (modulus B)) ≤ 2 * G2 := by
        nlinarith
      rw [mul_add, h3] at h2
      linarith
    refine h1.trans ?_
    have := harmonic_add_two_le k
    have h5 : 0 ≤ G2 / modulus B ^ 2 := by positivity
    push_cast
    rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
    exact mul_le_mul_of_nonneg_right this h5

/-- `∑_{τ ≤ t} (6 + log τ) / τ ≤ 6 (1 + log t) + (log t)² / 2`. -/
theorem sum_six_add_log_le (t : ℕ) : ∑ r ∈ range (t + 1), (6 + Real.log ((r : ℝ) + 1)) /
    ((r : ℝ) + 1) ≤ 6 * (1 + Real.log ((t : ℝ) + 1)) + 1 / 2 * Real.log ((t : ℝ) + 1) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    push_cast
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    set a := (t : ℝ) + 1 with ha
    set x := (a + 1)⁻¹ with hx
    have hx0 : 0 < x := by positivity
    have hxa : x * (a + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hx1 : x < 1 := by nlinarith
    have hx2 : x ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ a := by rw [ha]; linarith [Nat.cast_nonneg (α := ℝ) t]
      nlinarith
    have ha1 : a / (a + 1) = 1 - x := by
      rw [div_eq_mul_inv, ← hx]; linarith
    have hδ : Real.log (a + 1) - Real.log a = -Real.log (1 - x) := by
      rw [← ha1, Real.log_div ht.ne' (by positivity)]; ring
    have hlow : x + x ^ 2 / 2 ≤ -Real.log (1 - x) := by
      have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_pos hx0])
      have h2 := sum_le_hasSum (range 2) (fun i _ => by positivity) h1
      norm_num [sum_range_succ] at h2
      linarith
    have hupp : -Real.log (1 - x) ≤ 2 * x := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 (show 0 < 1 - x by linarith))
      rw [Real.log_inv] at h1
      have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      linarith
    rw [← hδ] at hlow hupp
    have hL : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
    set L := Real.log (a + 1)
    set L' := Real.log a
    have h3 : (6 + L) / (a + 1) = (6 + L) * x := div_eq_mul_inv _ _
    rw [h3]
    have h4 : (6 + L) * (x + x ^ 2 / 2) ≤ (6 + L) * (L - L') :=
      mul_le_mul_of_nonneg_left hlow (by linarith)
    have h5 : (L - L') ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    nlinarith [mul_nonneg hL (sq_nonneg x)]

/-- **Theorem 9, the averages.** [`E ‖β̃^t - β*‖² ≤ (6 (1 + log t) + (log t)² / 2) / t · G² / σ²`
for every `t ≥ 1`](goal), where `β̃^t` is the average of the first `t` iterates. -/
theorem integral_sq_dist_average_le (h : SDASetting P μ v B θ β p βs) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, sqDist (fun i => 1 / (t : ℝ) * ∑ r ∈ range t, β r ω i) βs ∂P ≤
      (6 * (1 + Real.log t) + 1 / 2 * Real.log t ^ 2) / t *
        (secondMoment μ v / modulus B ^ 2) := by
  have := h.isProbabilityMeasure
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hG : 0 ≤ secondMoment μ v / modulus B ^ 2 :=
    div_nonneg (zero_le_one.trans (one_le_secondMoment h.value_meas h.value_sq h.value_one))
      (sq_nonneg _)
  have hconv (ω) : sqDist (fun i => 1 / (t : ℝ) * ∑ r ∈ range t, β r ω i) βs ≤
      1 / (t : ℝ) * ∑ r ∈ range t, sqDist (β r ω) βs := by
    simp only [sqDist]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : 1 / (t : ℝ) * ∑ r ∈ range t, β r ω i - βs i =
        1 / (t : ℝ) * ∑ r ∈ range t, (β r ω i - βs i) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
    have h2 := sq_sum_le_card_mul_sum_sq (s := range t) (f := fun r => β r ω i - βs i)
    rw [card_range] at h2
    rw [h1, mul_pow, div_pow, one_pow]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hint := (integrable_finsetSum (range t) fun r _ => h.integrable_sqDist r).const_mul
    (1 / (t : ℝ))
  have hsum : ∑ r ∈ range t, ∫ ω, sqDist (β r ω) βs ∂P ≤
      (6 * (1 + Real.log t) + 1 / 2 * Real.log t ^ 2) *
        (secondMoment μ v / modulus B ^ 2) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h1 (r : ℕ) := integral_sq_dist_le h (Nat.le_add_left 1 r)
    simp only [Nat.add_sub_cancel] at h1
    push_cast at h1 ⊢
    refine (sum_le_sum fun r _ => h1 r).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_six_add_log_le s) hG
  calc _ ≤ ∫ ω, 1 / (t : ℝ) * ∑ r ∈ range t, sqDist (β r ω) βs ∂P :=
        integral_mono_of_nonneg (.of_forall fun ω => sum_nonneg fun i _ => sq_nonneg _) hint
          (.of_forall hconv)
    _ = 1 / (t : ℝ) * ∑ r ∈ range t, ∫ ω, sqDist (β r ω) βs ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun r _ => h.integrable_sqDist r]
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
        ring

end ExperimentLib.GaoKroer
