/-
# Supergradients of a function on `[0, 1]`

A function `g` is a supergradient of `Ψ` on `[0, 1]` if `Ψ y ≤ Ψ x + (y − x) g x` for all
`x, y ∈ [0, 1]`. Mathlib has no supergradient (or subgradient) API for real functions; these are
the two facts the shadow-price argument of Bright, Delarue and Lobel needs.

## Main results

* `antitoneOn_of_supergradient`: a supergradient is antitone on `[0, 1]`.
* `sub_eq_integral_of_supergradient`: `Ψ 1 − Ψ 0 = ∫₀¹ g`, with no differentiability or
  continuity assumed (`abs_sub_integral_le_of_supergradient` is the partition estimate behind it).

## References

* Bright, Delarue and Lobel, "Reducing Marketplace Interference Bias Via Shadow Prices"
  (arXiv:2205.02274), Proposition 6 and Theorem 8.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Filter Topology MeasureTheory

@[expose] public section

/-- **Supergradients are antitone.** If [`g x` is a supergradient of `Ψ` at each point of
`[0, 1]`](hyp:h), then [`g` is antitone on `[0, 1]`](goal). -/
theorem antitoneOn_of_supergradient (Ψ g : ℝ → ℝ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Ψ y ≤ Ψ x + (y - x) * g x) :
    AntitoneOn g (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 := h x hx y hy
  have h2 := h y hy x hx
  have hd : 0 < y - x := sub_pos.mpr hlt
  have : 0 ≤ (y - x) * (g x - g y) := by nlinarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right this hd)

/-- The partition estimate behind `sub_eq_integral_of_supergradient`: after `k` of `n` equal steps,
`Ψ` minus the integral has moved by at most `(g 0 − g (k/n))/n`. -/
theorem abs_sub_integral_le_of_supergradient (Ψ g : ℝ → ℝ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Ψ y ≤ Ψ x + (y - x) * g x)
    (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    |Ψ (k / n) - Ψ 0 - ∫ x in (0 : ℝ)..(k / n), g x| ≤ (1 / n) * (g 0 - g (k / n)) := by
  have hanti := antitoneOn_of_supergradient Ψ g h
  have hint : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, IntervalIntegrable g volume x y :=
    fun x hx y hy => (hanti.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem : ∀ m : ℕ, m ≤ n → (m : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun m hm =>
    ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr hm)⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    have ha := hmem k (Nat.le_of_succ_le hk)
    have hc := hmem (k + 1) hk
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    set a : ℝ := (k : ℝ) / n with hadef
    set c : ℝ := ((k + 1 : ℕ) : ℝ) / n with hcdef
    set d : ℝ := 1 / n with hddef
    have hcad : c - a = d := by
      rw [hadef, hcdef, hddef]
      push_cast
      ring
    have hd : 0 ≤ d := by rw [hddef]; positivity
    have hac : a ≤ c := by linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 h0 a ha) (hint a ha c hc)
    have hupper : ∫ x in a..c, g x ≤ d * g a := by
      have := intervalIntegral.integral_mono_on hac (hint a ha c hc)
        (intervalIntegrable_const (c := g a))
        (fun x hx => hanti ha ⟨ha.1.trans hx.1, hx.2.trans hc.2⟩ hx.1)
      simpa [hcad] using this
    have hlower : d * g c ≤ ∫ x in a..c, g x := by
      have := intervalIntegral.integral_mono_on hac (intervalIntegrable_const (c := g c))
        (hint a ha c hc)
        (fun x hx => hanti ⟨ha.1.trans hx.1, hx.2.trans hc.2⟩ hc hx.2)
      simpa [hcad] using this
    have h1 := h a ha c hc
    have h2 := h c hc a ha
    have hac' : a - c = -d := by linarith
    rw [hcad] at h1
    rw [hac'] at h2
    rw [abs_le] at ih' ⊢
    constructor <;> nlinarith [ih'.1, ih'.2]

/-- **Fundamental theorem for supergradients.** If [`g x` is a supergradient of `Ψ` at each point of
`[0, 1]`](hyp:h), then [the increment of `Ψ` over `[0, 1]` is the integral of `g`](goal). No
differentiability or continuity of `Ψ` or `g` is assumed. -/
theorem sub_eq_integral_of_supergradient (Ψ g : ℝ → ℝ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Ψ y ≤ Ψ x + (y - x) * g x) :
    Ψ 1 - Ψ 0 = ∫ x in (0 : ℝ)..1, g x := by
  have hbound : ∀ n : ℕ, |Ψ 1 - Ψ 0 - ∫ x in (0 : ℝ)..1, g x| ≤
      (1 / ((n : ℝ) + 1)) * (g 0 - g 1) := by
    intro n
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    have := abs_sub_integral_le_of_supergradient Ψ g h (n + 1) n.succ_pos (n + 1) le_rfl
    rw [div_self hn] at this
    simpa using this
  have hlim : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (g 0 - g 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (g 0 - g 1)
  have hle := ge_of_tendsto' hlim hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
