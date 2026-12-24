/-
The fifth equivalent statement of §3.2.6 (Lindon, Sanden & Shirikian, arXiv:2205.14762v2): the
quantile bands of eq. (7) are disjoint at some `p ∈ [0, 1]` iff the bands on the distribution
functions are disjoint at some `x`.

* `exists_qUpper_lt_qLower_iff`: for nondecreasing right-continuous `G`, `H` with values in
  `[0, 1]`, the upper quantile band of `H` lies strictly below the lower quantile band of `G` at
  some `p ∈ [0, 1]` iff `H(x) − G(x) > ε_G + ε_H` at some `x`.
* `quantile_bands_disjoint_iff`, `quantile_bands_disjoint_ecdf_iff` (**§3.2.6, bullet 5**).
* `measure_quantileR_band_fail_le` (**eq. (7)** for the right-continuous quantile).
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.IID
public import ExperimentLib.Papers.LindonSandenShirikian.Quantile

@[expose] public section

open MeasureTheory Set ProbabilityTheory

namespace ExperimentLib
namespace LindonSandenShirikian

variable {G H : ℝ → ℝ} {εg εh : ℝ}

/-- The upper quantile band of `H` lies strictly below the lower quantile band of `G` at some
`p ∈ [0, 1]` iff `H(x) − G(x) > ε_G + ε_H` at some `x`. Right-continuity of `G` makes the
inequality between the bands strict. -/
theorem exists_qUpper_lt_qLower_iff (hG : Monotone G) (hH : Monotone H)
    (hGr : ∀ x, ContinuousWithinAt G (Ici x) x) (hG1 : UnitValued G) (hH1 : UnitValued H)
    (hεg : 0 < εg) (hεh : 0 < εh) :
    (∃ p, 0 ≤ p ∧ p ≤ 1 ∧ qUpper H (p + εh) < qLower G (p - εg)) ↔
      ∃ x, εg + εh < H x - G x := by
  constructor
  · rintro ⟨p, -, -, hlt⟩
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hHx : p + εh < H x := by
      by_contra hcon
      push Not at hcon
      exact absurd (lt_of_le_of_lt (le_sSup ⟨x, hcon, rfl⟩ : (x : EReal) ≤ qUpper H (p + εh)) hx1)
        (lt_irrefl _)
    unfold qLower at hx2
    split_ifs at hx2 with hp
    · obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := lt_sSup_iff.1 hx2
      have hGx : G x ≤ G y := hG (EReal.coe_lt_coe_iff.1 hxy).le
      have hy' : G y < p - εg := hy
      exact ⟨x, by linarith⟩
    · exact absurd hx2 not_lt_bot
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp1, hp2⟩ := exists_between (by linarith : G x + εg < H x - εh)
    have h0 := (hG1 x).1
    have h1 := (hH1 x).2
    refine ⟨p, by linarith, by linarith, ?_⟩
    -- the upper band of `H` is at most `x`
    have hU : qUpper H (p + εh) ≤ (x : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [EReal.coe_le_coe_iff]
      by_contra hxy
      push Not at hxy
      have h2 := hH hxy.le
      have h3 : H y ≤ p + εh := hy
      linarith
    -- by right-continuity `G` stays below `p − ε_G` a little to the right of `x`
    have hev : ∀ᶠ y in nhdsWithin x (Ici x), G y < p - εg :=
      (hGr x).eventually_lt_const (by linarith)
    have hev' : ∀ᶠ y in nhdsWithin x (Ioi x), G y < p - εg :=
      hev.filter_mono (nhdsWithin_mono x Ioi_subset_Ici_self)
    obtain ⟨y, hy, hxy⟩ := (hev'.and self_mem_nhdsWithin).exists
    have hL : (y : EReal) ≤ qLower G (p - εg) := by
      unfold qLower
      rw [ite_eq_left (by linarith)]
      exact le_sSup ⟨y, hy, rfl⟩
    exact lt_of_le_of_lt hU (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hxy) hL)

variable {Ga Gb : ℝ → ℝ} {εa εb : ℝ}

/-- **§3.2.6, bullet 5.** For nondecreasing right-continuous `[0, 1]`-valued `G_a`, `G_b` and
positive radii, the quantile bands of eq. (7) are disjoint at some `p ∈ [0, 1]` iff the band on `d`
excludes `0` at some `x` (bullet 3). -/
theorem quantile_bands_disjoint_iff (hGa : Monotone Ga) (hGb : Monotone Gb)
    (hGar : ∀ x, ContinuousWithinAt Ga (Ici x) x) (hGbr : ∀ x, ContinuousWithinAt Gb (Ici x) x)
    (hGa1 : UnitValued Ga) (hGb1 : UnitValued Gb) (hεa : 0 < εa) (hεb : 0 < εb) :
    (∃ p, 0 ≤ p ∧ p ≤ 1 ∧ (qUpper Ga (p + εa) < qLower Gb (p - εb) ∨
        qUpper Gb (p + εb) < qLower Ga (p - εa))) ↔
      ∃ x, 0 < diffL Ga Gb εa εb x ∨ diffU Ga Gb εa εb x < 0 := by
  have h1 := exists_qUpper_lt_qLower_iff hGb hGa hGbr hGb1 hGa1 hεb hεa
  have h2 := exists_qUpper_lt_qLower_iff hGa hGb hGar hGa1 hGb1 hεa hεb
  constructor
  · rintro ⟨p, hp0, hp1, h | h⟩
    · obtain ⟨x, hx⟩ := h1.1 ⟨p, hp0, hp1, h⟩
      exact ⟨x, Or.inr ((diffU_neg_iff hGa1 hGb1 hεa hεb x).2 (by linarith))⟩
    · obtain ⟨x, hx⟩ := h2.1 ⟨p, hp0, hp1, h⟩
      exact ⟨x, Or.inl ((diffL_pos_iff hGa1 hGb1 hεa hεb x).2 hx)⟩
  · rintro ⟨x, h | h⟩
    · obtain ⟨p, hp0, hp1, hp⟩ := h2.2 ⟨x, (diffL_pos_iff hGa1 hGb1 hεa hεb x).1 h⟩
      exact ⟨p, hp0, hp1, Or.inr hp⟩
    · have := (diffU_neg_iff hGa1 hGb1 hεa hεb x).1 h
      obtain ⟨p, hp0, hp1, hp⟩ := h1.2 ⟨x, by linarith⟩
      exact ⟨p, hp0, hp1, Or.inl hp⟩

/-- An empirical distribution function is nondecreasing. -/
lemma ecdf_monotone (xs : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : Monotone (ecdf xs n) := by
  have : NeZero n := ⟨by omega⟩
  have e : ecdf xs n = empiricalCdfOfFintype (fun i : Fin n => xs i) :=
    funext (ecdf_eq_empiricalCdfOfFintype xs n)
  rw [e]
  exact (empiricalCdfOfFintype fun i : Fin n => xs i).mono

/-- An empirical distribution function is right-continuous. -/
lemma ecdf_rightContinuous (xs : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ContinuousWithinAt (ecdf xs n) (Ici x) x := by
  have : NeZero n := ⟨by omega⟩
  have e : ecdf xs n = empiricalCdfOfFintype (fun i : Fin n => xs i) :=
    funext (ecdf_eq_empiricalCdfOfFintype xs n)
  rw [e]
  exact (empiricalCdfOfFintype fun i : Fin n => xs i).right_continuous x

/-- **§3.2.6, bullet 5, for samples.** For any two real samples of sizes `n_a, n_b ≥ 1` (ties
allowed) and positive radii, the quantile bands are disjoint at some `p ∈ [0, 1]` iff the band on
`d` excludes `0` at some `x`. -/
theorem quantile_bands_disjoint_ecdf_iff (xs ys : ℕ → ℝ) {na nb : ℕ} (hna : 1 ≤ na)
    (hnb : 1 ≤ nb) (hεa : 0 < εa) (hεb : 0 < εb) :
    (∃ p, 0 ≤ p ∧ p ≤ 1 ∧ (qUpper (ecdf xs na) (p + εa) < qLower (ecdf ys nb) (p - εb) ∨
        qUpper (ecdf ys nb) (p + εb) < qLower (ecdf xs na) (p - εa))) ↔
      ∃ x, 0 < diffL (ecdf xs na) (ecdf ys nb) εa εb x ∨
        diffU (ecdf xs na) (ecdf ys nb) εa εb x < 0 :=
  quantile_bands_disjoint_iff (ecdf_monotone xs hna) (ecdf_monotone ys hnb)
    (ecdf_rightContinuous xs hna) (ecdf_rightContinuous ys hnb) (ecdf_unitValued xs na)
    (ecdf_unitValued ys nb) hεa hεb

/-- **Eq. (7)** for the right-continuous quantile `sup {x : F(x) ≤ p}`: the quantile band at radius
`ε_n(α)` fails with probability at most `α`. -/
theorem measure_quantileR_band_fail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Fn : ℕ → Ω → ℝ → ℝ} {F : ℝ → ℝ} (h : DKW μ Fn F) {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    μ {ω | ¬ ∀ p, qLower (Fn n ω) (p - dkwEps n α) ≤ quantileR F p ∧
        quantileR F p ≤ qUpper (Fn n ω) (p + dkwEps n α)} ≤ ENNReal.ofReal α :=
  of_bands (fun _ hω p => quantileR_band hω p) (band_fail_le h hn hα0 hα2)

end LindonSandenShirikian
end ExperimentLib
