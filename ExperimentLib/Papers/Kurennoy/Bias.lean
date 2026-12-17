module

public import ExperimentLib.Papers.Kurennoy.Unbiased
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The bias bound for EARL (Theorem 3.2(a))

Without the additivity assumption A3, EARL is biased, but its bias is controlled by the mixed
third derivatives of the average response surface `μ(x, y)`:
`|E[τ̂_EARL] - GATE| ≤ sup_{(0,1)²} (|∂³μ/∂x²∂y| + |∂³μ/∂x∂y²|)`.

We follow the paper's proof. Step 1 (`E_score_mul_eq`, `integral_earlRV_eq_pdY`): under A1 and
A2, `E[τ̂_EARL] = q⁻¹ ∂μ/∂y(q, p)`. The paper obtains this by differentiating a partial
Horvitz–Thompson reweighting under the integral sign; we compute the derivative of the
polynomial `μ` directly (the score identity `d/dy y^z (1-y)^{1-z} = y^z (1-y)^{1-z} Z̃`) and then
remove the unallocated and the non-neighbouring terms with A2(ii) and A2(i). Steps 2–4
(`abs_sub_le_of_sep`) are the paper's three mean-value arguments, carried out for any function
of the separable polynomial form `μ(x, y) = ∑ₖ aₖ(x) bₖ(y)` with `μ(0, ·)` constant.

Partial derivatives are encoded with `deriv` of sections: `pdX f x y = d/dx f(x, y)` and
`pdY f x y = d/dy f(x, y)`. The paper's `∂³μ/∂x²∂y` is `pdX (pdX (pdY μ))` and its
`∂³μ/∂x∂y²` is `pdY (pdX (pdY μ))`; `μ` is a polynomial, so the order of differentiation does
not matter.

## Main results

* `earl_bias_le` (**Theorem 3.2(a)**).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Polynomial Set
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

/-! ### Partial derivatives and separable polynomial surfaces -/

/-- The partial derivative in the first argument, `∂f/∂x (x, y)`. -/
noncomputable def pdX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun x' => f x' y) x

/-- The partial derivative in the second argument, `∂f/∂y (x, y)`. -/
noncomputable def pdY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun y' => f x y') y

section Separable

variable {ι : Type*} [Fintype ι]

/-- A separable polynomial surface `(x, y) ↦ ∑ₖ aₖ(x) bₖ(y)`. -/
noncomputable def sepF (a b : ι → ℝ[X]) (x y : ℝ) : ℝ := ∑ k, (a k).eval x * (b k).eval y

lemma hasDerivAt_sepF_y (a b : ι → ℝ[X]) (x y : ℝ) :
    HasDerivAt (fun y' => sepF a b x y') (sepF a (fun k => (b k).derivative) x y) y := by
  unfold sepF
  exact HasDerivAt.fun_sum fun k _ => ((b k).hasDerivAt y).const_mul _

lemma hasDerivAt_sepF_x (a b : ι → ℝ[X]) (x y : ℝ) :
    HasDerivAt (fun x' => sepF a b x' y) (sepF (fun k => (a k).derivative) b x y) x := by
  unfold sepF
  exact HasDerivAt.fun_sum fun k _ => ((a k).hasDerivAt x).mul_const _

lemma pdY_sepF (a b : ι → ℝ[X]) : pdY (sepF a b) = sepF a (fun k => (b k).derivative) := by
  funext x y; exact (hasDerivAt_sepF_y a b x y).deriv

lemma pdX_sepF (a b : ι → ℝ[X]) : pdX (sepF a b) = sepF (fun k => (a k).derivative) b := by
  funext x y; exact (hasDerivAt_sepF_x a b x y).deriv

lemma continuous_sepF_x (a b : ι → ℝ[X]) (y : ℝ) : Continuous fun x => sepF a b x y := by
  unfold sepF
  exact continuous_finsetSum _ fun k _ =>
    (Polynomial.differentiable (a k)).continuous.mul continuous_const

lemma continuous_sepF_y (a b : ι → ℝ[X]) (x : ℝ) : Continuous fun y => sepF a b x y := by
  unfold sepF
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (Polynomial.differentiable (b k)).continuous

/-- The derivative of `μ` along the segment from `(x₀, y₀)` in direction `(dx, dy)`. -/
lemma hasDerivAt_sepF_line (a b : ι → ℝ[X]) (x₀ y₀ dx dy t : ℝ) :
    HasDerivAt (fun t => sepF a b (x₀ + t * dx) (y₀ + t * dy))
      (sepF (fun k => (a k).derivative) b (x₀ + t * dx) (y₀ + t * dy) * dx +
        sepF a (fun k => (b k).derivative) (x₀ + t * dx) (y₀ + t * dy) * dy) t := by
  have hx : HasDerivAt (fun t : ℝ => x₀ + t * dx) dx t := by
    simpa using ((hasDerivAt_id t).mul_const dx).const_add x₀
  have hy : HasDerivAt (fun t : ℝ => y₀ + t * dy) dy t := by
    simpa using ((hasDerivAt_id t).mul_const dy).const_add y₀
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (HasDerivAt.comp t ((a k).hasDerivAt (x₀ + t * dx)) hx).mul
      (HasDerivAt.comp t ((b k).hasDerivAt (y₀ + t * dy)) hy)
  convert h using 1
  · funext t'; simp only [sepF, Function.comp_apply, Pi.mul_apply]
  · simp only [sepF, Finset.sum_mul, ← Finset.sum_add_distrib, Function.comp_apply]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **Steps 2–4 of the proof of Theorem 3.2(a)**, for a separable polynomial surface `μ` with
`μ(0, ·)` constant: `|q⁻¹ ∂μ/∂y(q, p) - (μ(1,1) - μ(1,0))|` is at most any bound `K` on
`|∂³μ/∂x²∂y| + |∂³μ/∂x∂y²|` over `(0, 1)²`. -/
theorem abs_sub_le_of_sep (a b : ι → ℝ[X]) (h0 : ∀ y, sepF a b 0 y = sepF a b 0 0)
    {q p K : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hK : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      |pdX (pdX (pdY (sepF a b))) x y| + |pdY (pdX (pdY (sepF a b))) x y| ≤ K) :
    |pdY (sepF a b) q p / q - (sepF a b 1 1 - sepF a b 1 0)| ≤ K := by
  set a1 := fun k => (a k).derivative
  set a2 := fun k => (a1 k).derivative
  set b1 := fun k => (b k).derivative
  set b2 := fun k => (b1 k).derivative
  simp only [pdY_sepF, pdX_sepF] at hK ⊢
  -- `∂μ/∂y(0, ·) ≡ 0`
  have hy0 : ∀ y, sepF a b1 0 y = 0 := fun y => by
    rw [← (hasDerivAt_sepF_y a b 0 y).deriv]
    rw [show (fun y' => sepF a b 0 y') = fun _ => sepF a b 0 0 from funext h0]
    exact deriv_const _ _
  -- Step 2: `GATE = ∂²μ/∂x∂y(η, ξ)`
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun y => sepF a b 1 y)
    (fun y => sepF a b1 1 y) zero_lt_one (continuous_sepF_y a b 1).continuousOn
    fun y _ => hasDerivAt_sepF_y a b 1 y
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun x => sepF a b1 x ξ)
    (fun x => sepF a1 b1 x ξ) zero_lt_one (continuous_sepF_x a b1 ξ).continuousOn
    fun x _ => hasDerivAt_sepF_x a b1 x ξ
  -- Step 3: `q⁻¹ ∂μ/∂y(q, p) = ∂²μ/∂x∂y(x̃, p)`
  obtain ⟨xt, hxt, hxteq⟩ := exists_hasDerivAt_eq_slope (fun x => sepF a b1 x p)
    (fun x => sepF a1 b1 x p) hq0 (continuous_sepF_x a b1 p).continuousOn
    fun x _ => hasDerivAt_sepF_x a b1 x p
  simp only [hy0, sub_zero, div_one] at hξeq hηeq hxteq
  -- Step 4: the mean-value theorem along the segment from `(x̃, p)` to `(η, ξ)`
  obtain ⟨t, ht, hteq⟩ := exists_hasDerivAt_eq_slope
    (fun t => sepF a1 b1 (xt + t * (η - xt)) (p + t * (ξ - p)))
    (fun t => sepF a2 b1 (xt + t * (η - xt)) (p + t * (ξ - p)) * (η - xt) +
      sepF a1 b2 (xt + t * (η - xt)) (p + t * (ξ - p)) * (ξ - p)) zero_lt_one
    (HasDerivAt.continuousOn fun t _ => hasDerivAt_sepF_line a1 b1 xt p _ _ t)
    fun t _ => hasDerivAt_sepF_line a1 b1 xt p _ _ t
  simp only [zero_mul, add_zero, one_mul, sub_zero, div_one,
    show xt + (η - xt) = η by ring, show p + (ξ - p) = ξ by ring] at hteq
  obtain ⟨hxt0, hxt1⟩ := hxt
  obtain ⟨hη0, hη1⟩ := hη
  obtain ⟨hξ0, hξ1⟩ := hξ
  obtain ⟨ht0, ht1⟩ := ht
  have hX : xt + t * (η - xt) ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hY : p + t * (ξ - p) ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hb := hK _ hX _ hY
  change |sepF a2 b1 _ _| + |sepF a1 b2 _ _| ≤ K at hb
  have hdx : |η - xt| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdy : |ξ - p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← hxteq, ← hξeq, ← hηeq, abs_sub_comm, ← hteq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine le_trans ?_ hb
  gcongr
  · exact mul_le_of_le_one_right (abs_nonneg _) hdx
  · exact mul_le_of_le_one_right (abs_nonneg _) hdy

end Separable

/-! ### `μ` is a separable polynomial surface -/

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-- The Bernoulli mass as a polynomial: `X` if `b`, else `1 - X`. -/
noncomputable def bwP (b : Bool) : ℝ[X] := if b then X else 1 - X

@[simp] lemma eval_bwP (x : ℝ) (b : Bool) : (bwP b).eval x = bw x b := by
  cases b <;> simp [bwP, bw]

/-- The allocation part `∏ᵣ x^{sᵣ}(1-x)^{1-sᵣ}` of the weight, as a polynomial in `x`. -/
noncomputable def polyS (c : Cfg R) : ℝ[X] := ∏ r, bwP (c r).1

/-- The assignment part `∏ᵣ y^{zᵣ}(1-y)^{1-zᵣ}` of the weight, as a polynomial in `y`. -/
noncomputable def polyZ (c : Cfg R) : ℝ[X] := ∏ r, bwP (c r).2

omit [DecidableEq R] in
lemma wt_eq_eval (x y : ℝ) (c : Cfg R) :
    wt x y c = (polyS c).eval x * (polyZ c).eval y := by
  simp [wt, cellW, polyS, polyZ, eval_prod, Finset.prod_mul_distrib]

/-- The coefficient polynomials in `x` of `μ`. -/
noncomputable def muPolyX (_e : A → Cfg R → ℝ) (k : A × Cfg R) : ℝ[X] := polyS k.2

/-- The coefficient polynomials in `y` of `μ`. -/
noncomputable def muPolyY (e : A → Cfg R → ℝ) (k : A × Cfg R) : ℝ[X] :=
  C ((1 / (Fintype.card A : ℝ)) * e k.1 k.2) * polyZ k.2

omit [DecidableEq A] in
lemma muBar_eq_sepF (e : A → Cfg R → ℝ) :
    (fun x y => muBar x y e) = sepF (muPolyX e) (muPolyY e) := by
  funext x y
  simp only [muBar, muA, sepF, muPolyX, muPolyY, Fintype.sum_prod_type, Finset.mul_sum,
    eval_mul, eval_C, wt_eq_eval]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

/-- Under A2(ii), `μ_a(0, ·)` is constant: with no unit allocated, the assignment rate is
irrelevant. -/
lemma muA_zero_left {Da : Finset R} {f : Cfg R → ℝ} (hf : ExclWouldBe Da f) (y : ℝ) :
    muA 0 y f = f fun _ => (false, false) := by
  have hpt : ∀ c, wt 0 y c * f c = wt 0 y c * f fun _ => (false, false) := by
    intro c
    by_cases hs : ∀ r, (c r).1 = false
    · rw [hf c (fun _ => (false, false)) (fun r => by simp [hs r])
        (fun r _ h => by simp [hs r] at h)]
    · push Not at hs
      obtain ⟨r, hr⟩ := hs
      have hr' : (c r).1 = true := by simpa using hr
      have : wt 0 y c = 0 := by
        rw [wt]
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        simp [cellW, bw, hr']
      rw [this, zero_mul, zero_mul]
  have hsum : ∑ c : Cfg R, wt 0 y c = 1 := by
    simp only [wt]
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun r _ => ?_
    simp [cellW, Fintype.sum_prod_type, bw]
  rw [muA, Finset.sum_congr rfl fun c _ => hpt c, ← Finset.sum_mul, hsum, one_mul]

/-! ### Step 1: `E[τ̂_EARL] = q⁻¹ ∂μ/∂y(q, p)` -/

lemma eval_derivative_bwP {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    (bwP b).derivative.eval p = bw p b * zt p b := by
  have : p * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' (by linarith)
  have h1 : 1 - p ≠ 0 := by linarith
  cases b <;> simp [bwP, bw, zt, ind] <;> field_simp

/-- The score identity `d/dy ∏ᵣ y^{zᵣ}(1-y)^{1-zᵣ} = (∏ᵣ y^{zᵣ}(1-y)^{1-zᵣ}) ∑ᵣ Z̃ᵣ`. -/
lemma eval_derivative_polyZ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : Cfg R) :
    (polyZ c).derivative.eval p = (polyZ c).eval p * ∑ r, zt p (c r).2 := by
  rw [polyZ, derivative_prod_finset, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [eval_mul, eval_derivative_bwP hp0 hp1, eval_prod, eval_prod, ← mul_assoc,
    show bw p (c r).2 = (bwP (c r).2).eval p by simp, Finset.prod_erase_mul _ _ (mem_univ r)]

variable {q p : ℝ}

omit [DecidableEq A] [Fintype A] in
/-- The design-level heart of Step 1: under A2, `E[(∑ᵣ Z̃ᵣ) e_a] = q E[φ_a e_a]`. -/
lemma E_score_mul_eq (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (D : A → Finset R) (a : A) {f : Cfg R → ℝ} (hloc : IsLocal (D a) f)
    (hex : ExclWouldBe (D a) f) :
    (dA1 hq0 hq1 hp0 hp1).E (fun c => (∑ r, zt p (c r).2) * f c) =
      q * (dA1 hq0 hq1 hp0 hp1).E (fun c => phi q p D a c * f c) := by
  have hqne : q ≠ 0 := hq0.ne'
  have hterm : ∀ r, (dA1 (R := R) hq0 hq1 hp0 hp1).E (fun c => zt p (c r).2 * f c) =
      if r ∈ D a then q * (dA1 (R := R) hq0 hq1 hp0 hp1).E
        (fun c => wEarl q (c r).1 * zt p (c r).2 * f c) else 0 := by
    intro r
    split_ifs with hr
    · have hsplit : ∀ c : Cfg R, zt p (c r).2 * f c =
          q * (wEarl q (c r).1 * zt p (c r).2 * f c) +
            (1 - ind (c r).1) * zt p (c r).2 * f c := fun c => by
        simp only [wEarl]; field_simp; ring
      rw [FiniteDesign.E_congr _ hsplit, FiniteDesign.E_add, FiniteDesign.E_const_mul]
      have hk : ∀ c, f (Function.update c r (false, true)) =
          f (Function.update c r (false, false)) := fun c => by
        refine hex _ _ (fun r' => ?_) (fun r' _ hs => ?_)
        · by_cases h : r' = r
          · subst h; simp
          · simp [Function.update_of_ne h]
        · by_cases h : r' = r
          · subst h; simp at hs
          · simp [Function.update_of_ne h]
      rw [E_unalloc_mul_eq_zero hq0 hq1 hp0 hp1 r f hk, add_zero]
    · rw [des_E_condition _ _ _ _ r]
      have hcell : ∀ v : Bool × Bool, (dA1 (R := R) hq0 hq1 hp0 hp1).E
          (fun c => zt p (Function.update c r v r).2 * f (Function.update c r v)) =
          zt p v.2 * (dA1 (R := R) hq0 hq1 hp0 hp1).E f := fun v => by
        rw [← FiniteDesign.E_const_mul]
        refine FiniteDesign.E_congr _ fun c => ?_
        rw [Function.update_self, hloc _ c fun r' hr' => ?_]
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hr' hr)]
      simp only [hcell]
      have h1 : 1 - p ≠ 0 := by linarith
      have hpp : p * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' h1
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, cellW, bw, zt, ind]
      simp
      field_simp
      ring
  have hL : ∀ c : Cfg R, (∑ r, zt p (c r).2) * f c = ∑ r, zt p (c r).2 * f c := fun c =>
    Finset.sum_mul _ _ _
  have hR : ∀ c : Cfg R, phi q p D a c * f c =
      ∑ r ∈ D a, wEarl q (c r).1 * zt p (c r).2 * f c := fun c => by
    rw [phi, phiC, Finset.sum_mul]
  rw [FiniteDesign.E_congr _ hL, FiniteDesign.E_sum, FiniteDesign.E_congr _ hR,
    FiniteDesign.E_sum, Finset.mul_sum]
  simp only [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {S Z : Ω → R → Bool}

/-- **Step 1 of the proof of Theorem 3.2.** Under A1 and A2, with integrable outcomes,
`E[τ̂_EARL] = q⁻¹ ∂μ/∂y(q, p)`. -/
theorem integral_earlRV_eq_pdY (h : Assumption1 q p P S Z) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hY : ∀ a, Integrable (Y a) P) (h2 : Assumption2 D (eOf P S Z Y)) :
    ∫ ω, earlRV q p D S Z Y ω ∂P = pdY (fun x y => muBar x y (eOf P S Z Y)) q p / q := by
  set e := eOf P S Z Y
  have hq := h.q_pos
  rw [integral_earlRV h D hY, muBar_eq_sepF, pdY_sepF]
  simp only [sepF, muPolyX, muPolyY, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_mul, eval_C, eval_derivative_polyZ h.p_pos h.p_lt_one, Fintype.sum_prod_type]
  rw [eq_div_iff hq.ne', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := E_score_mul_eq h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a (h2 a).1 (h2 a).2
  rw [show h.design = dA1 h.q_pos h.q_lt_one h.p_pos h.p_lt_one from rfl]
  rw [mul_assoc, mul_comm _ q, ← this, des_E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [wt_eq_eval]; ring

/-- **Theorem 3.2(a).** Under A1 and A2, with integrable outcomes, for every `K` that bounds
`|∂³μ/∂x²∂y| + |∂³μ/∂x∂y²|` on `(0, 1)²`, `|E[τ̂_EARL] - GATE| ≤ K`. Here
`μ(x, y) = muBar x y e`, `∂³μ/∂x²∂y` is `pdX (pdX (pdY μ))` and `∂³μ/∂x∂y²` is
`pdY (pdX (pdY μ))`. -/
theorem earl_bias_le (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) (h2 : Assumption2 D (eOf P S Z Y)) {K : ℝ}
    (hK : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      |pdX (pdX (pdY (fun x y => muBar x y (eOf P S Z Y)))) x y| +
        |pdY (pdX (pdY (fun x y => muBar x y (eOf P S Z Y)))) x y| ≤ K) :
    |∫ ω, earlRV q p D S Z Y ω ∂P - gate (eOf P S Z Y)| ≤ K := by
  set e := eOf P S Z Y
  rw [integral_earlRV_eq_pdY h D hY h2, gate_eq_muBar]
  rw [muBar_eq_sepF] at hK ⊢
  have h1 : sepF (muPolyX e) (muPolyY e) 1 1 = muBar 1 1 e := by
    rw [← muBar_eq_sepF]
  have h0 : sepF (muPolyX e) (muPolyY e) 1 0 = muBar 1 0 e := by
    rw [← muBar_eq_sepF]
  rw [← h1, ← h0]
  refine abs_sub_le_of_sep _ _ (fun y => ?_) h.q_pos h.q_lt_one h.p_pos h.p_lt_one hK
  rw [← muBar_eq_sepF]
  simp only [muBar]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by
    rw [muA_zero_left (h2 a).2, muA_zero_left (h2 a).2]

end ExperimentLib.Kurennoy
