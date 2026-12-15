/-
Confidence bands on distribution functions and on their difference (Lindon, Sanden & Shirikian,
arXiv:2205.14762v2, §3.2), as deterministic statements.

The bands of eq. (6) are clipped to `[0, 1]`: `F^u = min(1, F_n + ε)` and `F^l = max(0, F_n − ε)`.
Every probability statement of §3.2–3.3 follows from one event, `‖F_n − F‖∞ ≤ ε` for each arm
(`Within`). This file proves what holds on that event, for any functions on any index set `X`;
`Probability.lean` and `Sequential.lean` turn these into probability statements.

* `mem_band`: eq. (5) on the event, `F^l ≤ F ≤ F^u`.
* `diffL_le_diff_le_diffU` (**Proposition 3.1**): `d^l ≤ F_b − F_a ≤ d^u`.
* `ciSup_diff_mem`, `ciInf_diff_mem` (**Corollary 3.2**): the same for the supremum and the
  infimum over `x`.
* `normLow_le_supNorm`, `supNorm_le_normUp` (**Corollary 3.3**, corrected): with
  `l = max(0, sup d^l, −inf d^u)` and `u = max(|inf d^l|, |sup d^u|)`, `l ≤ ‖F_b − F_a‖∞ ≤ u`.
  `min_le_normLowPrinted`: the printed `l = max(|inf d^u|, |sup d^l|)` is at least
  `min(1, ε_a, ε_b) > 0` whenever the two empirical distribution functions coincide, so under
  `F_a = F_b` the printed interval excludes `‖F_b − F_a‖∞ = 0` (`supNorm_lt_normLowPrinted`).
* `diffL_pos_iff`, `diffU_neg_iff` (**Theorem 3.4**, **Corollary 3.5**): `d^l(x) > 0` iff
  `F_{n_b}(x) − F_{n_a}(x) > ε_a + ε_b`. `exists_diffL_pos_iff`: the test rejects iff
  `sup_x (F_{n_b} − F_{n_a}) > ε_a + ε_b`. `diffL_nonpos_of_null`: under the null and on the
  event it never rejects.
* `exists_reject_two_iff`, `normLow_pos_iff`, `sup_inf_iff_exists`, `reject_iff_bands_disjoint`
  (§3.2.6 and its list of equivalent statements).
* `absLow_le_abs_le` (eq. (23)): the band on `|d|`.
* `diffU_sub_diffL_le`, `normUp_le_of_width` (§3.2.7): the band on `d` has half-width at most
  `ε_a + ε_b`; a band that contains `0` and has width at most `τ` gives `u ≤ τ`.
* `stops_of_width`, `stops_of_width_two` (§3.3.3): once the width is below `τ`, the tests of
  Table 1 have stopped.
* `lt_of_accept`, `neg_lt_of_accept`, `abs_lt_of_accept` (Table 1, approximate acceptance).
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Sign.Defs

@[expose] public section

open Set

namespace ExperimentLib
namespace LindonSandenShirikian

variable {X : Type*}

/-! ### Bands on one distribution function, eqs. (5)–(6) -/

/-- The upper band `F^u(x) = min(1, F_n(x) + ε)` of eq. (6). -/
def bandU (G : X → ℝ) (ε : ℝ) (x : X) : ℝ := min 1 (G x + ε)

/-- The lower band `F^l(x) = max(0, F_n(x) − ε)` of eq. (6). -/
def bandL (G : X → ℝ) (ε : ℝ) (x : X) : ℝ := max 0 (G x - ε)

/-- `‖G − F‖∞ ≤ ε`, written pointwise: the event on which the bands of eq. (6) cover `F`. -/
def Within (G F : X → ℝ) (ε : ℝ) : Prop := ∀ x, |G x - F x| ≤ ε

/-- A function with values in `[0, 1]`, such as a distribution function or an empirical one. -/
def UnitValued (F : X → ℝ) : Prop := ∀ x, 0 ≤ F x ∧ F x ≤ 1

/-- **Eq. (5) on the event `‖F_n − F‖∞ ≤ ε`**: the clipped band contains `F`. -/
theorem mem_band {G F : X → ℝ} {ε : ℝ} (hW : Within G F ε) (hF : UnitValued F) (x : X) :
    bandL G ε x ≤ F x ∧ F x ≤ bandU G ε x := by
  have h := abs_le.1 (hW x)
  exact ⟨max_le (hF x).1 (by linarith [h.2]), le_min (hF x).2 (by linarith [h.1])⟩

lemma bandU_le_one (G : X → ℝ) (ε : ℝ) (x : X) : bandU G ε x ≤ 1 := min_le_left _ _

lemma bandL_nonneg (G : X → ℝ) (ε : ℝ) (x : X) : 0 ≤ bandL G ε x := le_max_left _ _

lemma bandU_nonneg {G : X → ℝ} {ε : ℝ} (hG : UnitValued G) (hε : 0 ≤ ε) (x : X) :
    0 ≤ bandU G ε x :=
  le_min zero_le_one (by linarith [(hG x).1])

lemma bandL_le_one {G : X → ℝ} {ε : ℝ} (hG : UnitValued G) (hε : 0 ≤ ε) (x : X) :
    bandL G ε x ≤ 1 :=
  max_le zero_le_one (by linarith [(hG x).2])

/-- The band has width at most `2ε`. -/
lemma bandU_sub_bandL_le (G : X → ℝ) (ε : ℝ) (x : X) : bandU G ε x - bandL G ε x ≤ 2 * ε := by
  have h1 : bandU G ε x ≤ G x + ε := min_le_right _ _
  have h2 : G x - ε ≤ bandL G ε x := le_max_right _ _
  linarith

/-! ### The band on the difference, Proposition 3.1 -/

/-- `d^u(x) = F_{n_b}^u(x) − F_{n_a}^l(x)` (Proposition 3.1). `Ga`, `Gb` are the empirical
distribution functions of arms A and B, and `εa`, `εb` their radii (`ε_{n_a}(α/2)` and
`ε_{n_b}(α/2)` in the paper). -/
def diffU (Ga Gb : X → ℝ) (εa εb : ℝ) (x : X) : ℝ := bandU Gb εb x - bandL Ga εa x

/-- `d^l(x) = F_{n_b}^l(x) − F_{n_a}^u(x)` (Proposition 3.1). -/
def diffL (Ga Gb : X → ℝ) (εa εb : ℝ) (x : X) : ℝ := bandL Gb εb x - bandU Ga εa x

variable {Ga Gb Fa Fb : X → ℝ} {εa εb : ℝ}

/-- **Proposition 3.1 on the event.** If each empirical distribution function is within its
radius of the truth, `d^l ≤ F_b − F_a ≤ d^u` at every `x`. -/
theorem diffL_le_diff_le_diffU (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (x : X) :
    diffL Ga Gb εa εb x ≤ Fb x - Fa x ∧ Fb x - Fa x ≤ diffU Ga Gb εa εb x := by
  obtain ⟨ha1, ha2⟩ := mem_band ha hFa x
  obtain ⟨hb1, hb2⟩ := mem_band hb hFb x
  unfold diffL diffU
  constructor <;> linarith

lemma diffU_le_one (Ga Gb : X → ℝ) (εa εb : ℝ) (x : X) : diffU Ga Gb εa εb x ≤ 1 := by
  have := bandU_le_one Gb εb x
  have := bandL_nonneg Ga εa x
  unfold diffU; linarith

lemma neg_one_le_diffL (Ga Gb : X → ℝ) (εa εb : ℝ) (x : X) : -1 ≤ diffL Ga Gb εa εb x := by
  have := bandU_le_one Ga εa x
  have := bandL_nonneg Gb εb x
  unfold diffL; linarith

lemma neg_one_le_diffU (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hεa : 0 ≤ εa)
    (hεb : 0 ≤ εb) (x : X) : -1 ≤ diffU Ga Gb εa εb x := by
  have := bandU_nonneg hGb hεb x
  have := bandL_le_one hGa hεa x
  unfold diffU; linarith

lemma diffL_le_one (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hεa : 0 ≤ εa)
    (hεb : 0 ≤ εb) (x : X) : diffL Ga Gb εa εb x ≤ 1 := by
  have := bandU_nonneg hGa hεa x
  have := bandL_le_one hGb hεb x
  unfold diffL; linarith

lemma diff_le_one (hFa : UnitValued Fa) (hFb : UnitValued Fb) (x : X) : Fb x - Fa x ≤ 1 := by
  linarith [(hFa x).1, (hFb x).2]

lemma neg_one_le_diff (hFa : UnitValued Fa) (hFb : UnitValued Fb) (x : X) :
    -1 ≤ Fb x - Fa x := by
  linarith [(hFa x).2, (hFb x).1]

lemma abs_diff_le_one (hFa : UnitValued Fa) (hFb : UnitValued Fb) (x : X) :
    |Fb x - Fa x| ≤ 1 :=
  abs_le.2 ⟨neg_one_le_diff hFa hFb x, diff_le_one hFa hFb x⟩

lemma bddAbove_diffU (Ga Gb : X → ℝ) (εa εb : ℝ) :
    BddAbove (range fun x => diffU Ga Gb εa εb x) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact diffU_le_one Ga Gb εa εb x⟩

lemma bddBelow_diffL (Ga Gb : X → ℝ) (εa εb : ℝ) :
    BddBelow (range fun x => diffL Ga Gb εa εb x) :=
  ⟨-1, by rintro _ ⟨x, rfl⟩; exact neg_one_le_diffL Ga Gb εa εb x⟩

lemma bddAbove_diffL (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hεa : 0 ≤ εa)
    (hεb : 0 ≤ εb) : BddAbove (range fun x => diffL Ga Gb εa εb x) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact diffL_le_one hGa hGb hεa hεb x⟩

lemma bddBelow_diffU (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hεa : 0 ≤ εa)
    (hεb : 0 ≤ εb) : BddBelow (range fun x => diffU Ga Gb εa εb x) :=
  ⟨-1, by rintro _ ⟨x, rfl⟩; exact neg_one_le_diffU hGa hGb hεa hεb x⟩

lemma bddAbove_diff (hFa : UnitValued Fa) (hFb : UnitValued Fb) :
    BddAbove (range fun x => Fb x - Fa x) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact diff_le_one hFa hFb x⟩

lemma bddBelow_diff (hFa : UnitValued Fa) (hFb : UnitValued Fb) :
    BddBelow (range fun x => Fb x - Fa x) :=
  ⟨-1, by rintro _ ⟨x, rfl⟩; exact neg_one_le_diff hFa hFb x⟩

lemma bddAbove_abs_diff (hFa : UnitValued Fa) (hFb : UnitValued Fb) :
    BddAbove (range fun x => |Fb x - Fa x|) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_diff_le_one hFa hFb x⟩

/-- Wider bands give a smaller lower band on the difference: `d^l` is antitone in the radii.
This makes the tests of Theorem 3.4 nested in the level. -/
lemma diffL_anti_eps {εa' εb' : ℝ} (ha : εa' ≤ εa) (hb : εb' ≤ εb) (x : X) :
    diffL Ga Gb εa εb x ≤ diffL Ga Gb εa' εb' x := by
  unfold diffL bandL bandU
  have h1 : max 0 (Gb x - εb) ≤ max 0 (Gb x - εb') := max_le_max le_rfl (by linarith)
  have h2 : min 1 (Ga x + εa') ≤ min 1 (Ga x + εa) := min_le_min le_rfl (by linarith)
  linarith

/-- `d^u` is monotone in the radii. -/
lemma diffU_mono_eps {εa' εb' : ℝ} (ha : εa' ≤ εa) (hb : εb' ≤ εb) (x : X) :
    diffU Ga Gb εa' εb' x ≤ diffU Ga Gb εa εb x := by
  unfold diffU bandL bandU
  have h1 : min 1 (Gb x + εb') ≤ min 1 (Gb x + εb) := min_le_min le_rfl (by linarith)
  have h2 : max 0 (Ga x - εa) ≤ max 0 (Ga x - εa') := max_le_max le_rfl (by linarith)
  linarith

/-! ### Corollary 3.2: the supremum and the infimum of the difference -/

/-- **Corollary 3.2, supremum, on the event.** `sup d^l ≤ sup (F_b − F_a) ≤ sup d^u`. -/
theorem ciSup_diff_mem (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) :
    (⨆ x, diffL Ga Gb εa εb x) ≤ (⨆ x, (Fb x - Fa x)) ∧
      (⨆ x, (Fb x - Fa x)) ≤ ⨆ x, diffU Ga Gb εa εb x :=
  ⟨ciSup_mono (bddAbove_diff hFa hFb) fun x => (diffL_le_diff_le_diffU ha hb hFa hFb x).1,
    ciSup_mono (bddAbove_diffU Ga Gb εa εb) fun x => (diffL_le_diff_le_diffU ha hb hFa hFb x).2⟩

/-- **Corollary 3.2, infimum, on the event.** `inf d^l ≤ inf (F_b − F_a) ≤ inf d^u`. -/
theorem ciInf_diff_mem (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) :
    (⨅ x, diffL Ga Gb εa εb x) ≤ (⨅ x, (Fb x - Fa x)) ∧
      (⨅ x, (Fb x - Fa x)) ≤ ⨅ x, diffU Ga Gb εa εb x :=
  ⟨ciInf_mono (bddBelow_diffL Ga Gb εa εb) fun x => (diffL_le_diff_le_diffU ha hb hFa hFb x).1,
    ciInf_mono (bddBelow_diff hFa hFb) fun x => (diffL_le_diff_le_diffU ha hb hFa hFb x).2⟩

/-! ### Corollary 3.3: the sup-norm of the difference -/

/-- The sup-norm `‖f‖∞ = sup_x |f(x)|`. -/
noncomputable def supNorm (f : X → ℝ) : ℝ := ⨆ x, |f x|

/-- The lower end of the Corollary 3.3 interval, corrected: `l = max(0, sup d^l, −inf d^u)`, the
supremum over `x` of the lower end `g(d^u(x), d^l(x))` of the band on `|d|` (eq. (23)). -/
noncomputable def normLow (Ga Gb : X → ℝ) (εa εb : ℝ) : ℝ :=
  max 0 (max (⨆ x, diffL Ga Gb εa εb x) (-⨅ x, diffU Ga Gb εa εb x))

/-- The upper end of the Corollary 3.3 interval, as printed: `u = max(|inf d^l|, |sup d^u|)`. -/
noncomputable def normUp (Ga Gb : X → ℝ) (εa εb : ℝ) : ℝ :=
  max |⨅ x, diffL Ga Gb εa εb x| |⨆ x, diffU Ga Gb εa εb x|

/-- The lower end of the Corollary 3.3 interval as printed: `l = max(|inf d^u|, |sup d^l|)`. -/
noncomputable def normLowPrinted (Ga Gb : X → ℝ) (εa εb : ℝ) : ℝ :=
  max |⨅ x, diffU Ga Gb εa εb x| |⨆ x, diffL Ga Gb εa εb x|

/-- **Corollary 3.3, upper end, on the event.** `‖F_b − F_a‖∞ ≤ u`. -/
theorem supNorm_le_normUp [Nonempty X] (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) :
    supNorm (fun x => Fb x - Fa x) ≤ normUp Ga Gb εa εb := by
  unfold supNorm
  refine ciSup_le fun x => ?_
  show |Fb x - Fa x| ≤ _
  obtain ⟨h1, h2⟩ := diffL_le_diff_le_diffU ha hb hFa hFb x
  have hU : diffU Ga Gb εa εb x ≤ ⨆ y, diffU Ga Gb εa εb y :=
    le_ciSup (bddAbove_diffU Ga Gb εa εb) x
  have hL : (⨅ y, diffL Ga Gb εa εb y) ≤ diffL Ga Gb εa εb x :=
    ciInf_le (bddBelow_diffL Ga Gb εa εb) x
  have hU' := le_abs_self (⨆ y, diffU Ga Gb εa εb y)
  have hL' := neg_abs_le (⨅ y, diffL Ga Gb εa εb y)
  have hm1 := le_max_left |⨅ y, diffL Ga Gb εa εb y| |⨆ y, diffU Ga Gb εa εb y|
  have hm2 := le_max_right |⨅ y, diffL Ga Gb εa εb y| |⨆ y, diffU Ga Gb εa εb y|
  unfold normUp
  rw [abs_le]
  constructor <;> linarith

/-- **Corollary 3.3, corrected lower end, on the event.** `max(0, sup d^l, −inf d^u) ≤
‖F_b − F_a‖∞`. -/
theorem normLow_le_supNorm [Nonempty X] (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) :
    normLow Ga Gb εa εb ≤ supNorm (fun x => Fb x - Fa x) := by
  have hbdd := bddAbove_abs_diff hFa hFb
  have hle : ∀ x, |Fb x - Fa x| ≤ supNorm (fun x => Fb x - Fa x) := fun x => le_ciSup hbdd x
  obtain ⟨x0⟩ := ‹Nonempty X›
  refine max_le ((abs_nonneg _).trans (hle x0)) (max_le ?_ ?_)
  · refine ciSup_le fun x => ?_
    exact ((diffL_le_diff_le_diffU ha hb hFa hFb x).1.trans (le_abs_self _)).trans (hle x)
  · have : -supNorm (fun x => Fb x - Fa x) ≤ ⨅ x, diffU Ga Gb εa εb x := by
      refine le_ciInf fun x => ?_
      have h1 := (diffL_le_diff_le_diffU ha hb hFa hFb x).2
      have h2 := neg_abs_le (Fb x - Fa x)
      have h3 := hle x
      linarith
    linarith

/-- **Corollary 3.3, corrected, on the event:** `‖F_b − F_a‖∞ ∈ [l, u]` with
`l = max(0, sup d^l, −inf d^u)`. -/
theorem supNorm_mem [Nonempty X] (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) :
    normLow Ga Gb εa εb ≤ supNorm (fun x => Fb x - Fa x) ∧
      supNorm (fun x => Fb x - Fa x) ≤ normUp Ga Gb εa εb :=
  ⟨normLow_le_supNorm ha hb hFa hFb, supNorm_le_normUp ha hb hFa hFb⟩

/-- When the two empirical distribution functions coincide, `d^l ≤ −min(1, ε_a, ε_b)`
everywhere. -/
lemma diffL_le_neg_min_of_eq {G : X → ℝ} (hG : UnitValued G) (hεb : 0 < εb)
    (x : X) : diffL G G εa εb x ≤ -min 1 (min εa εb) := by
  have hc1 := min_le_left 1 (min εa εb)
  have hc2 : min 1 (min εa εb) ≤ εa := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : min 1 (min εa εb) ≤ εb := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨h0, h1⟩ := hG x
  unfold diffL bandL bandU
  rcases le_total 0 (G x - εb) with h | h <;> rcases le_total 1 (G x + εa) with h' | h'
  · rw [max_eq_right h, min_eq_left h']; linarith
  · rw [max_eq_right h, min_eq_right h']; linarith
  · rw [max_eq_left h, min_eq_left h']; linarith
  · rw [max_eq_left h, min_eq_right h']; linarith

/-- **Corollary 3.3 as printed fails.** When the two empirical distribution functions coincide
and the radii are positive, the printed lower end `max(|inf d^u|, |sup d^l|)` is at least
`min(1, ε_a, ε_b) > 0`. -/
theorem min_le_normLowPrinted [Nonempty X] {G : X → ℝ} (hG : UnitValued G) (hεa : 0 < εa)
    (hεb : 0 < εb) : min 1 (min εa εb) ≤ normLowPrinted G G εa εb := by
  have hsup : (⨆ x, diffL G G εa εb x) ≤ -min 1 (min εa εb) :=
    ciSup_le fun x => diffL_le_neg_min_of_eq hG hεb x
  have hpos : 0 < min 1 (min εa εb) := lt_min one_pos (lt_min hεa hεb)
  have habs : min 1 (min εa εb) ≤ |⨆ x, diffL G G εa εb x| := by
    rw [abs_of_neg (by linarith)]
    linarith
  exact habs.trans (le_max_right _ _)

/-- **Corollary 3.3 as printed excludes the truth.** If `F_a = F_b` (the null of §3.2.6) and the
two empirical distribution functions coincide, the printed interval `[l, u]` does not contain
`‖F_b − F_a‖∞ = 0`, even though the band event holds whenever the empirical functions are within
their radii. -/
theorem supNorm_lt_normLowPrinted [Nonempty X] {F G : X → ℝ} (hG : UnitValued G) (hεa : 0 < εa)
    (hεb : 0 < εb) : supNorm (fun x => F x - F x) < normLowPrinted G G εa εb := by
  have h0 : supNorm (fun x => F x - F x) = 0 := by simp [supNorm]
  rw [h0]
  exact lt_of_lt_of_le (lt_min one_pos (lt_min hεa hεb)) (min_le_normLowPrinted hG hεa hεb)

/-! ### Theorem 3.4 and Corollary 3.5: the one-sided tests -/

/-- **Theorem 3.4, the rejection region.** For `[0,1]`-valued empirical distribution functions
and positive radii, `d^l(x) > 0` iff `F_{n_b}(x) − F_{n_a}(x) > ε_a + ε_b`. -/
theorem diffL_pos_iff (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hεa : 0 < εa)
    (hεb : 0 < εb) (x : X) : 0 < diffL Ga Gb εa εb x ↔ εa + εb < Gb x - Ga x := by
  obtain ⟨ha0, ha1⟩ := hGa x
  obtain ⟨hb0, hb1⟩ := hGb x
  unfold diffL bandL bandU
  rcases le_total 0 (Gb x - εb) with h | h <;> rcases le_total 1 (Ga x + εa) with h' | h'
  · rw [max_eq_right h, min_eq_left h']; constructor <;> intro h'' <;> linarith
  · rw [max_eq_right h, min_eq_right h']; constructor <;> intro h'' <;> linarith
  · rw [max_eq_left h, min_eq_left h']; constructor <;> intro h'' <;> linarith
  · rw [max_eq_left h, min_eq_right h']; constructor <;> intro h'' <;> linarith

/-- **Corollary 3.5, the rejection region.** `d^u(x) < 0` iff
`F_{n_a}(x) − F_{n_b}(x) > ε_a + ε_b`. -/
theorem diffU_neg_iff (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hεa : 0 < εa)
    (hεb : 0 < εb) (x : X) : diffU Ga Gb εa εb x < 0 ↔ εa + εb < Ga x - Gb x := by
  obtain ⟨ha0, ha1⟩ := hGa x
  obtain ⟨hb0, hb1⟩ := hGb x
  unfold diffU bandL bandU
  rcases le_total 0 (Ga x - εa) with h | h <;> rcases le_total 1 (Gb x + εb) with h' | h'
  · rw [max_eq_right h, min_eq_left h']; constructor <;> intro h'' <;> linarith
  · rw [max_eq_right h, min_eq_right h']; constructor <;> intro h'' <;> linarith
  · rw [max_eq_left h, min_eq_left h']; constructor <;> intro h'' <;> linarith
  · rw [max_eq_left h, min_eq_right h']; constructor <;> intro h'' <;> linarith

lemma bddAbove_empDiff (hGa : UnitValued Ga) (hGb : UnitValued Gb) :
    BddAbove (range fun x => Gb x - Ga x) := bddAbove_diff hGa hGb

/-- **Theorem 3.4.** The test of `A ≼ B` rejects (`sup_x d^l(x) > 0`, equivalently some
`d^l(x) > 0`) iff `sup_x (F_{n_b} − F_{n_a}) > ε_a + ε_b`, i.e. iff
`‖d_{n_a,n_b}^+‖∞ > ε_{n_a,n_b}(α)`. -/
theorem exists_diffL_pos_iff [Nonempty X] (hGa : UnitValued Ga) (hGb : UnitValued Gb)
    (hεa : 0 < εa) (hεb : 0 < εb) :
    (∃ x, 0 < diffL Ga Gb εa εb x) ↔ εa + εb < ⨆ x, (Gb x - Ga x) := by
  rw [lt_ciSup_iff (bddAbove_empDiff hGa hGb)]
  exact exists_congr fun x => diffL_pos_iff hGa hGb hεa hεb x

/-- The same with the supremum of the band: `sup_x d^l(x) > 0` iff some `d^l(x) > 0`. -/
theorem ciSup_diffL_pos_iff [Nonempty X] (hGa : UnitValued Ga) (hGb : UnitValued Gb)
    (hεa : 0 ≤ εa) (hεb : 0 ≤ εb) :
    0 < (⨆ x, diffL Ga Gb εa εb x) ↔ ∃ x, 0 < diffL Ga Gb εa εb x :=
  lt_ciSup_iff (bddAbove_diffL hGa hGb hεa hεb)

/-- **Corollary 3.5.** The test of `A ≽ B` rejects (some `d^u(x) < 0`) iff
`sup_x (F_{n_a} − F_{n_b}) > ε_a + ε_b`, i.e. iff `‖d_{n_a,n_b}^-‖∞ > ε_{n_a,n_b}(α)`. -/
theorem exists_diffU_neg_iff [Nonempty X] (hGa : UnitValued Ga) (hGb : UnitValued Gb)
    (hεa : 0 < εa) (hεb : 0 < εb) :
    (∃ x, diffU Ga Gb εa εb x < 0) ↔ εa + εb < ⨆ x, (Ga x - Gb x) := by
  rw [lt_ciSup_iff (bddAbove_diff hGb hGa)]
  exact exists_congr fun x => diffU_neg_iff hGa hGb hεa hεb x

/-- **Theorem 3.4, validity on the event.** Under the null `F_a ≥ F_b` (`A ≼ B`), if both arms
are within their radii then `d^l ≤ 0` everywhere: the test does not reject. -/
theorem diffL_nonpos_of_null (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (h0 : ∀ x, Fb x ≤ Fa x) (x : X) :
    diffL Ga Gb εa εb x ≤ 0 := by
  have := (diffL_le_diff_le_diffU ha hb hFa hFb x).1
  linarith [h0 x]

/-- **Corollary 3.5, validity on the event.** Under the null `F_a ≤ F_b` (`A ≽ B`), `d^u ≥ 0`
everywhere. -/
theorem diffU_nonneg_of_null (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (h0 : ∀ x, Fa x ≤ Fb x) (x : X) :
    0 ≤ diffU Ga Gb εa εb x := by
  have := (diffL_le_diff_le_diffU ha hb hFa hFb x).2
  linarith [h0 x]

/-! ### §3.2.6: the test of `A =ᵈ B` and the equivalent statements -/

/-- **§3.2.6.** The test of `A =ᵈ B` rejects (some `d^l(x) > 0` or some `d^u(x) < 0`) iff
`‖F_{n_b} − F_{n_a}‖∞ > ε_a + ε_b`. -/
theorem exists_reject_two_iff [Nonempty X] (hGa : UnitValued Ga) (hGb : UnitValued Gb)
    (hεa : 0 < εa) (hεb : 0 < εb) :
    (∃ x, 0 < diffL Ga Gb εa εb x ∨ diffU Ga Gb εa εb x < 0) ↔
      εa + εb < supNorm (fun x => Gb x - Ga x) := by
  unfold supNorm
  rw [lt_ciSup_iff (bddAbove_abs_diff hGa hGb)]
  refine exists_congr fun x => ?_
  rw [diffL_pos_iff hGa hGb hεa hεb, diffU_neg_iff hGa hGb hεa hεb, lt_abs, neg_sub]

/-- **§3.2.6, validity on the event.** Under the null `F_a = F_b`, if both arms are within their
radii, the test of `A =ᵈ B` does not reject. -/
theorem not_reject_two_of_null (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (h0 : ∀ x, Fa x = Fb x) :
    ¬ ∃ x, 0 < diffL Ga Gb εa εb x ∨ diffU Ga Gb εa εb x < 0 := by
  rintro ⟨x, h | h⟩
  · exact absurd h (not_lt.2 (diffL_nonpos_of_null ha hb hFa hFb (fun y => (h0 y).ge) x))
  · exact absurd h (not_lt.2 (diffU_nonneg_of_null ha hb hFa hFb (fun y => (h0 y).le) x))

/-- **§3.2.6, first equivalence (corrected `l`).** `l > 0` iff `sup d^l > 0` or `inf d^u < 0`. -/
theorem normLow_pos_iff (Ga Gb : X → ℝ) (εa εb : ℝ) :
    0 < normLow Ga Gb εa εb ↔
      0 < (⨆ x, diffL Ga Gb εa εb x) ∨ (⨅ x, diffU Ga Gb εa εb x) < 0 := by
  unfold normLow
  rw [lt_max_iff, lt_max_iff, neg_pos]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl 0)
    · exact h
  · exact Or.inr

/-- **§3.2.6, second equivalence.** `sup d^l > 0` or `inf d^u < 0` iff the band on `d` excludes
`0` at some `x`. -/
theorem sup_inf_iff_exists [Nonempty X] (hGa : UnitValued Ga) (hGb : UnitValued Gb)
    (hεa : 0 ≤ εa) (hεb : 0 ≤ εb) :
    (0 < (⨆ x, diffL Ga Gb εa εb x) ∨ (⨅ x, diffU Ga Gb εa εb x) < 0) ↔
      ∃ x, 0 < diffL Ga Gb εa εb x ∨ diffU Ga Gb εa εb x < 0 := by
  rw [lt_ciSup_iff (bddAbove_diffL hGa hGb hεa hεb),
    ciInf_lt_iff (bddBelow_diffU hGa hGb hεa hεb), ← exists_or]

/-- **§3.2.6, third equivalence.** The band on `d` excludes `0` at `x` iff the two bands on the
distribution functions (eq. (8)) are disjoint at `x`. -/
theorem reject_iff_bands_disjoint (x : X) :
    (0 < diffL Ga Gb εa εb x ∨ diffU Ga Gb εa εb x < 0) ↔
      (bandU Ga εa x < bandL Gb εb x ∨ bandU Gb εb x < bandL Ga εa x) := by
  unfold diffL diffU
  rw [sub_pos, sub_neg]

/-- **§3.2.6, the first equivalence fails with the printed `l`.** When the two empirical
distribution functions coincide, the printed `l` is positive but the band on `d` contains `0`
everywhere (nothing is rejected). -/
theorem normLowPrinted_pos_not_reject [Nonempty X] {G : X → ℝ} (hG : UnitValued G)
    (hεa : 0 < εa) (hεb : 0 < εb) :
    0 < normLowPrinted G G εa εb ∧ ¬ ∃ x, 0 < diffL G G εa εb x ∨ diffU G G εa εb x < 0 := by
  refine ⟨lt_of_lt_of_le (lt_min one_pos (lt_min hεa hεb)) (min_le_normLowPrinted hG hεa hεb),
    ?_⟩
  rw [exists_reject_two_iff hG hG hεa hεb]
  have h0 : supNorm (fun x => G x - G x) = 0 := by simp [supNorm]
  rw [h0]
  exact not_lt.2 (by linarith)

/-! ### Eq. (23): the band on `|d|` -/

/-- `g(u, l) = min(|u|, |l|)` if `u` and `l` have the same sign, and `0` otherwise
(Appendix A). -/
noncomputable def absLow (u l : ℝ) : ℝ :=
  if SignType.sign u = SignType.sign l then min |u| |l| else 0

/-- **Eq. (23).** If `l ≤ d ≤ u` then `g(u, l) ≤ |d| ≤ max(|u|, |l|)`. -/
theorem absLow_le_abs_le {l d u : ℝ} (hl : l ≤ d) (hu : d ≤ u) :
    absLow u l ≤ |d| ∧ |d| ≤ max |u| |l| := by
  refine ⟨?_, by rw [max_comm]; exact abs_le_max_abs_abs hl hu⟩
  unfold absLow
  split_ifs with h
  · by_cases hlu : l < 0 ∧ 0 < u
    · have h1 : SignType.sign u = 1 := sign_eq_one_iff.2 hlu.2
      have h2 : SignType.sign l = -1 := sign_eq_neg_one_iff.2 hlu.1
      rw [h1, h2] at h
      exact absurd h (by decide)
    · rcases not_and_or.1 hlu with h1 | h1
      · have h0 : 0 ≤ l := not_lt.1 h1
        rw [abs_of_nonneg (h0.trans hl)]
        exact (min_le_right _ _).trans (by rw [abs_of_nonneg h0]; exact hl)
      · have h0 : u ≤ 0 := not_lt.1 h1
        rw [abs_of_nonpos (hu.trans h0)]
        exact (min_le_left _ _).trans (by rw [abs_of_nonpos h0]; linarith)
  · exact abs_nonneg d

/-- **Eq. (23) on the event.** `g(d^u, d^l) ≤ |F_b − F_a| ≤ max(|d^u|, |d^l|)` at every `x`. -/
theorem abs_diff_mem (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (x : X) :
    absLow (diffU Ga Gb εa εb x) (diffL Ga Gb εa εb x) ≤ |Fb x - Fa x| ∧
      |Fb x - Fa x| ≤ max |diffU Ga Gb εa εb x| |diffL Ga Gb εa εb x| :=
  absLow_le_abs_le (diffL_le_diff_le_diffU ha hb hFa hFb x).1
    (diffL_le_diff_le_diffU ha hb hFa hFb x).2

/-! ### §3.2.7 and Table 1: width, approximate acceptance, stopping -/

/-- The band on `d` has width at most `2(ε_a + ε_b)`: its radius is at most `ε_{n_a,n_b}(α)`. -/
theorem diffU_sub_diffL_le (Ga Gb : X → ℝ) (εa εb : ℝ) (x : X) :
    diffU Ga Gb εa εb x - diffL Ga Gb εa εb x ≤ 2 * (εa + εb) := by
  have h1 := bandU_sub_bandL_le Ga εa x
  have h2 := bandU_sub_bandL_le Gb εb x
  unfold diffU diffL
  linarith

/-- **§3.2.7.** If the band on `d` contains `0` at every `x` and has width at most `τ`, then
`u ≤ τ`; with Corollary 3.3, `‖F_b − F_a‖∞ ≤ τ` on the event. -/
theorem normUp_le_of_width [Nonempty X] {τ : ℝ}
    (h0 : ∀ x, diffL Ga Gb εa εb x ≤ 0 ∧ 0 ≤ diffU Ga Gb εa εb x)
    (hw : ∀ x, diffU Ga Gb εa εb x - diffL Ga Gb εa εb x ≤ τ) : normUp Ga Gb εa εb ≤ τ := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  have hU1 : (⨆ x, diffU Ga Gb εa εb x) ≤ τ :=
    ciSup_le fun x => by linarith [hw x, (h0 x).1]
  have hU0 : 0 ≤ ⨆ x, diffU Ga Gb εa εb x :=
    le_ciSup_of_le (bddAbove_diffU Ga Gb εa εb) x0 (h0 x0).2
  have hL1 : -τ ≤ ⨅ x, diffL Ga Gb εa εb x :=
    le_ciInf fun x => by linarith [hw x, (h0 x).2]
  have hL0 : (⨅ x, diffL Ga Gb εa εb x) ≤ 0 :=
    ciInf_le_of_le (bddBelow_diffL Ga Gb εa εb) x0 (h0 x0).1
  unfold normUp
  refine max_le ?_ ?_
  · rw [abs_of_nonpos hL0]; linarith
  · rw [abs_of_nonneg hU0]; exact hU1

/-- **Table 1, `A ≼ B`, approximate acceptance.** On the event, `sup d^u < τ` gives
`F_b(x) − F_a(x) < τ` at every `x` (the paper's `F_a ≥ F_b − τ`). -/
theorem lt_of_accept (ha : Within Ga Fa εa) (hb : Within Gb Fb εb) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) {τ : ℝ} (hacc : (⨆ x, diffU Ga Gb εa εb x) < τ) (x : X) :
    Fb x - Fa x < τ :=
  lt_of_le_of_lt ((diffL_le_diff_le_diffU ha hb hFa hFb x).2.trans
    (le_ciSup (bddAbove_diffU Ga Gb εa εb) x)) hacc

/-- **Table 1, `A ≽ B`, approximate acceptance.** On the event, `inf d^l > −τ` gives
`F_b(x) − F_a(x) > −τ` at every `x` (the paper's `F_a ≤ F_b + τ`). -/
theorem neg_lt_of_accept (ha : Within Ga Fa εa) (hb : Within Gb Fb εb) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) {τ : ℝ} (hacc : -τ < ⨅ x, diffL Ga Gb εa εb x) (x : X) :
    -τ < Fb x - Fa x :=
  lt_of_lt_of_le hacc ((ciInf_le (bddBelow_diffL Ga Gb εa εb) x).trans
    (diffL_le_diff_le_diffU ha hb hFa hFb x).1)

/-- **Table 1, `A =ᵈ B`, approximate acceptance.** On the event, `u < τ` gives
`|F_b(x) − F_a(x)| < τ` at every `x`. -/
theorem abs_lt_of_accept [Nonempty X] (ha : Within Ga Fa εa) (hb : Within Gb Fb εb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) {τ : ℝ} (hacc : normUp Ga Gb εa εb < τ)
    (x : X) : |Fb x - Fa x| < τ :=
  lt_of_le_of_lt ((le_ciSup (bddAbove_abs_diff hFa hFb) x).trans
    (supNorm_le_normUp ha hb hFa hFb)) hacc

/-- **§3.3.3, the test of `A ≼ B` stops once the band is narrow.** If the band on `d` has width
at most `w < τ` everywhere, the test either rejects or approximately accepts. -/
theorem stops_of_width [Nonempty X] {w τ : ℝ}
    (hw : ∀ x, diffU Ga Gb εa εb x - diffL Ga Gb εa εb x ≤ w) (hwτ : w < τ) :
    (∃ x, 0 < diffL Ga Gb εa εb x) ∨ (⨆ x, diffU Ga Gb εa εb x) < τ := by
  by_cases h : ∃ x, 0 < diffL Ga Gb εa εb x
  · exact Or.inl h
  · push Not at h
    refine Or.inr (lt_of_le_of_lt (ciSup_le fun x => ?_) hwτ)
    linarith [hw x, h x]

/-- **§3.3.3, the test of `A =ᵈ B` stops once the band is narrow.** If the band on `d` has
width at most `w < τ` everywhere, the test either rejects or approximately accepts. -/
theorem stops_of_width_two [Nonempty X] {w τ : ℝ}
    (hw : ∀ x, diffU Ga Gb εa εb x - diffL Ga Gb εa εb x ≤ w) (hwτ : w < τ) :
    (∃ x, 0 < diffL Ga Gb εa εb x ∨ diffU Ga Gb εa εb x < 0) ∨ normUp Ga Gb εa εb < τ := by
  by_cases h : ∃ x, 0 < diffL Ga Gb εa εb x ∨ diffU Ga Gb εa εb x < 0
  · exact Or.inl h
  · push Not at h
    exact Or.inr (lt_of_le_of_lt (normUp_le_of_width h hw) hwτ)

end LindonSandenShirikian
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonSandenShirikian

@[deprecated (since := "2026-12-13")] alias printed_cor33_excludes := supNorm_lt_normLowPrinted

end ExperimentLib.LindonSandenShirikian
