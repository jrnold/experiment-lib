/-
The p-values of the band tests in closed form (Lindon, Sanden & Shirikian, arXiv:2205.14762v2,
Theorem 3.4, eqs. (11)–(15), §3.2.6 and §3.3.1).

The p-value of a family of level-`α` tests is `inf {α ∈ (0,1) : the test rejects at α}`, and `1`
if it never rejects (`pValueOf`: the paper's eq. (24), with the empty case filled in). By
`exists_diffL_pos_iff` the test of Theorem 3.4 rejects at level `α` iff
`D = ‖d^+_{n_a,n_b}‖∞ > ε_{n_a}(α/2) + ε_{n_b}(α/2)`, so its p-value is `pValueOf` of a
threshold family, and every closed form below is a statement about such a family.

* `dkwEps n α = √(log(2/α)/(2n))` (eq. (6)); `two_mul_exp_dkwEps`: `2 exp(−2nε²) = α`.
* `pValueOf_dkw_eq` (**eq. (12), corrected**): with `n_a = n_b = n` the p-value is
  `min(1, 4 exp(−nD²/2))`, the `p_n(D)` of eq. (13). The printed `2 exp(−nD²/2)` is half of
  it (`printedPValue_mul_two`). At the level equal to the printed value the test does not reject
  (`not_reject_at_printedPValue`); since rejection is strict, that alone does not refute (12), and
  `TestPValues.lean` proves the refutation (`printedPValue_false_rejection`).
* `pValueOf_sandwich_dkw` (**eq. (13)**): for unequal sample sizes the p-value lies between
  `p_{max(n_a,n_b)}(D)` and `p_{min(n_a,n_b)}(D)`.
* `pValueOf_or` (§3.2.6): the p-value of the test of `A =ᵈ B` is `min(p^≼, p^≽)`;
  `pValueOf_two_dkw`: with `n_a = n_b = n` it is `min(1, 4 exp(−n‖d‖∞²/2))`.
* `exists_reject_dkw_iff`, `never_rejects_one` (Appendix B): some level in `(0,1)` rejects iff
  `4 exp(−nD²/2) < 1`, not whenever `D > 0`; with `n_a = n_b = 1` no level rejects even at
  `D = 1`, and the root of eq. (11) is then above `1`.
* `dkw_radius_eq` (eq. (15)): with `n = 2 log(4/α)/r²` the radius `2ε_n(α/2)` equals `r`.
* `howardEps n α = 0.85 √((log log(en) + 0.8 log(1612/α))/n)` (eq. (19), written with `17/20`
  and `4/5`). `pValueOf_howard_eq` (**§3.3.1, corrected**): with `n_a = n_b = n` the sequential
  p-value is `min(1, 3224 exp(−(n((D/2)/0.85)² − log log(en))/0.8))`. The printed constant
  `3624` makes it larger by the factor `3624/3224` (`printedSeq_eq`, `howardRoot_lt_printedSeq`).
  `howardEps_anti`: `ε_n(α)` is nonincreasing in `n ≥ 1` for `α ≤ 1`;
  `pValueOf_sandwich_howard`: the sandwich for unequal sample sizes.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

@[expose] public section

open Set Real

namespace ExperimentLib
namespace LindonSandenShirikian

/-! ### The p-value of a family of tests -/

/-- The p-value of a family of level-`α` tests: `inf {α ∈ (0,1) : rej α}`, and `1` if no level
rejects (eq. (24); the paper's infimum over `[0, 1]` leaves the empty case undefined). -/
noncomputable def pValueOf (rej : ℝ → Prop) : ℝ :=
  sInf (insert 1 {α : ℝ | 0 < α ∧ α < 1 ∧ rej α})

lemma pValueOf_bddBelow (rej : ℝ → Prop) :
    BddBelow (insert (1 : ℝ) {α : ℝ | 0 < α ∧ α < 1 ∧ rej α}) := by
  refine ⟨0, ?_⟩
  rintro x (rfl | ⟨hx, -⟩)
  · exact zero_le_one
  · exact hx.le

lemma pValueOf_nonneg (rej : ℝ → Prop) : 0 ≤ pValueOf rej := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro x (rfl | ⟨hx, -⟩)
  · exact zero_le_one
  · exact hx.le

lemma pValueOf_le_one (rej : ℝ → Prop) : pValueOf rej ≤ 1 :=
  csInf_le (pValueOf_bddBelow rej) (mem_insert _ _)

/-- A level that rejects bounds the p-value. -/
lemma pValueOf_le {rej : ℝ → Prop} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (h : rej α) :
    pValueOf rej ≤ α :=
  csInf_le (pValueOf_bddBelow rej) (mem_insert_of_mem _ ⟨h0, h1, h⟩)

/-- If the family is nested (a test that rejects at `α` rejects at every larger level), a p-value
below `β < 1` means the level-`β` test rejects. -/
lemma rej_of_pValueOf_lt {rej : ℝ → Prop}
    (hmono : ∀ α β, 0 < α → α ≤ β → β < 1 → rej α → rej β) {β : ℝ} (hβ : β < 1)
    (h : pValueOf rej < β) : rej β := by
  obtain ⟨x, hx, hxβ⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
  rcases hx with rfl | ⟨hx0, -, hx⟩
  · exact absurd (hxβ.trans hβ) (lt_irrefl 1)
  · exact hmono x β hx0 hxβ.le hβ hx

/-- More rejecting levels, smaller p-value. -/
lemma pValueOf_anti {rej₁ rej₂ : ℝ → Prop} (h : ∀ α, 0 < α → α < 1 → rej₁ α → rej₂ α) :
    pValueOf rej₂ ≤ pValueOf rej₁ := by
  refine csInf_le_csInf (pValueOf_bddBelow rej₂) (insert_nonempty _ _) ?_
  refine insert_subset_insert ?_
  rintro α ⟨h0, h1, hr⟩
  exact ⟨h0, h1, h α h0 h1 hr⟩

/-- **§3.2.6.** The p-value of the union of two families is the minimum of their p-values:
`p = min(p^≼, p^≽)`. -/
theorem pValueOf_or (rej₁ rej₂ : ℝ → Prop) :
    pValueOf (fun α => rej₁ α ∨ rej₂ α) = min (pValueOf rej₁) (pValueOf rej₂) := by
  have hset : insert (1 : ℝ) {α : ℝ | 0 < α ∧ α < 1 ∧ (rej₁ α ∨ rej₂ α)} =
      insert 1 {α : ℝ | 0 < α ∧ α < 1 ∧ rej₁ α} ∪ insert 1 {α : ℝ | 0 < α ∧ α < 1 ∧ rej₂ α} := by
    ext x
    simp only [mem_insert_iff, mem_union, mem_ofPred_eq]
    tauto
  unfold pValueOf
  rw [hset, csInf_union (pValueOf_bddBelow rej₁) (insert_nonempty _ _) (pValueOf_bddBelow rej₂)
    (insert_nonempty _ _)]

/-- **The p-value of a threshold family.** If on `(0,1)` the test rejects exactly at the levels
above `c ≥ 0`, the p-value is `min(1, c)`. -/
theorem pValueOf_threshold {rej : ℝ → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ α, 0 < α → α < 1 → (rej α ↔ c < α)) : pValueOf rej = min 1 c := by
  have hset : {α : ℝ | 0 < α ∧ α < 1 ∧ rej α} = Ioo c 1 := by
    ext α
    simp only [mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨h0, h1, hr⟩
      exact ⟨(h α h0 h1).1 hr, h1⟩
    · rintro ⟨hcα, h1⟩
      have h0 : 0 < α := lt_of_le_of_lt hc hcα
      exact ⟨h0, h1, (h α h0 h1).2 hcα⟩
  unfold pValueOf
  rw [hset]
  rcases lt_or_ge c 1 with hc1 | hc1
  · rw [csInf_insert bddBelow_Ioo (nonempty_Ioo.2 hc1), csInf_Ioo hc1]
  · rw [Ioo_eq_empty (not_lt.2 hc1), insert_empty_eq, csInf_singleton, min_eq_left hc1]

/-! ### The fixed-`n` radius, eqs. (6) and (11)–(15) -/

/-- The fixed-`n` radius of eq. (6), `ε_n(α) = √(log(2/α)/(2n))` (`n` real so that eq. (15) can
be solved for it). -/
noncomputable def dkwEps (n α : ℝ) : ℝ := √(Real.log (2 / α) / (2 * n))

/-- **Eq. (6).** `ε_n(α)` solves `2 exp(−2nε²) = α`, so the DKW inequality (4) at `ε_n(α)` gives
the band (5). -/
theorem two_mul_exp_dkwEps {n α : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    2 * exp (-2 * n * dkwEps n α ^ 2) = α := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have h2n : (2 * n) ≠ 0 := by positivity
  unfold dkwEps
  rw [Real.sq_sqrt (div_nonneg hlog (by positivity))]
  have : -2 * n * (Real.log (2 / α) / (2 * n)) = -(Real.log (2 / α) * ((2 * n) / (2 * n))) := by
    ring
  rw [this, div_self h2n, mul_one, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  field_simp

lemma dkwEps_pos {n α : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα2 : α < 2) : 0 < dkwEps n α := by
  unfold dkwEps
  refine Real.sqrt_pos.2 (div_pos (Real.log_pos ?_) (by positivity))
  rw [lt_div_iff₀ hα0]; linarith

/-- `ε_n(α)` is nonincreasing in `n`. -/
lemma dkwEps_anti {n m α : ℝ} (hn : 0 < n) (hnm : n ≤ m) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    dkwEps m α ≤ dkwEps n α := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  unfold dkwEps
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog (by positivity) (by linarith))

/-- `ε_n(α)` is nonincreasing in the level `α > 0`, for every `n ≥ 0`. -/
lemma dkwEps_anti_level {n α β : ℝ} (hn : 0 ≤ n) (hα : 0 < α) (hαβ : α ≤ β) :
    dkwEps n β ≤ dkwEps n α := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  unfold dkwEps
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hα hαβ)

/-- `ε_n(α)` is strictly decreasing in the level on `(0, 2]`, for `n > 0`. -/
lemma dkwEps_strictAnti {n α β : ℝ} (hn : 0 < n) (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 2) :
    dkwEps n β < dkwEps n α := by
  have hβ0 : 0 < β := hα.trans hαβ
  unfold dkwEps
  refine Real.sqrt_lt_sqrt (div_nonneg (Real.log_nonneg ?_) (by positivity))
    (div_lt_div_of_pos_right ?_ (by positivity))
  · rw [le_div_iff₀ hβ0]; linarith
  · exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_left (by norm_num) hα hαβ)

/-- With equal sample sizes, the two-sample radius `ε_n(α/2) + ε_n(α/2)` is below `D ≥ 0` iff
`4 exp(−nD²/2) < α`: the root of eq. (11) is `4 exp(−nD²/2)`. -/
theorem two_dkwEps_half_lt_iff {n α D : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα4 : α < 4)
    (hD : 0 ≤ D) : 2 * dkwEps n (α / 2) < D ↔ 4 * exp (-(n * D ^ 2 / 2)) < α := by
  have h42 : 2 / (α / 2) = 4 / α := by rw [div_div_eq_mul_div]; ring
  have hlog : 0 < Real.log (4 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hrhs : 4 * exp (-(n * D ^ 2 / 2)) < α ↔ Real.log (4 / α) < n * D ^ 2 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), ← div_lt_iff₀' hα0,
      Real.log_lt_iff_lt_exp (by positivity)]
  rw [hrhs]
  unfold dkwEps
  rw [h42]
  rcases eq_or_lt_of_le hD with rfl | hD'
  · have e : n * (0 : ℝ) ^ 2 / 2 = 0 := by ring
    rw [e]
    constructor
    · intro h
      exact absurd h (not_lt.2 (by positivity))
    · intro h
      linarith
  · rw [← lt_div_iff₀' (two_pos : (0 : ℝ) < 2), Real.sqrt_lt' (by positivity),
      div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
    constructor <;> intro h <;> nlinarith

/-- **Eq. (12), corrected.** With `n_a = n_b = n` the p-value of the test of Theorem 3.4 is
`min(1, 4 exp(−nD²/2))`, `D = ‖d^+_{n_a,n_b}‖∞`, the `p_n(D)` of eq. (13). -/
theorem pValueOf_dkw_eq {n D : ℝ} (hn : 0 < n) (hD : 0 ≤ D) :
    pValueOf (fun α => 2 * dkwEps n (α / 2) < D) = min 1 (4 * exp (-(n * D ^ 2 / 2))) :=
  pValueOf_threshold (by positivity) fun α h0 h1 =>
    two_dkwEps_half_lt_iff hn h0 (by linarith) hD

/-- The value printed in eq. (12), `2 exp(−nD²/2)`. -/
noncomputable def printedPValue (n D : ℝ) : ℝ := 2 * exp (-(n * D ^ 2 / 2))

/-- The printed eq. (12) is half the root `4 exp(−nD²/2)` of eq. (11). -/
theorem printedPValue_mul_two (n D : ℝ) : printedPValue n D * 2 = 4 * exp (-(n * D ^ 2 / 2)) := by
  unfold printedPValue; ring

/-- At the level `α` equal to the printed value `2 exp(−nD²/2)` of eq. (12), the test of Theorem 3.4
does not reject. Rejection is strict, so the test does not reject at the true root either, and this
by itself does not show that eq. (12) is wrong; `printedPValue_lt_pLE` and
`printedPValue_false_rejection` do. -/
theorem not_reject_at_printedPValue {n D : ℝ} (hn : 0 < n) (hD : 0 ≤ D) :
    ¬ 2 * dkwEps n (printedPValue n D / 2) < D := by
  have hp : 0 < printedPValue n D := by unfold printedPValue; positivity
  have h1 : exp (-(n * D ^ 2 / 2)) ≤ exp 0 :=
    Real.exp_le_exp.2 (by have := mul_nonneg hn.le (sq_nonneg D); linarith)
  rw [Real.exp_zero] at h1
  have h4 : printedPValue n D < 4 := by unfold printedPValue; linarith
  rw [two_dkwEps_half_lt_iff hn hp h4 hD, ← printedPValue_mul_two]
  exact not_lt.2 (by linarith)

/-- **Eq. (13).** For sample sizes `n_a, n_b > 0`, the p-value lies between
`p_{max(n_a,n_b)}(D)` and `p_{min(n_a,n_b)}(D)`, where `p_n(D) = min(1, 4 exp(−nD²/2))`. -/
theorem pValueOf_sandwich_dkw {na nb D : ℝ} (ha : 0 < na) (hb : 0 < nb) (hD : 0 ≤ D) :
    min 1 (4 * exp (-(max na nb * D ^ 2 / 2))) ≤
        pValueOf (fun α => dkwEps na (α / 2) + dkwEps nb (α / 2) < D) ∧
      pValueOf (fun α => dkwEps na (α / 2) + dkwEps nb (α / 2) < D) ≤
        min 1 (4 * exp (-(min na nb * D ^ 2 / 2))) := by
  have hm : 0 < min na nb := lt_min ha hb
  have hM : 0 < max na nb := lt_max_of_lt_left ha
  rw [← pValueOf_dkw_eq hM hD, ← pValueOf_dkw_eq hm hD]
  constructor
  · refine pValueOf_anti fun α h0 h1 h => lt_of_le_of_lt ?_ h
    have e1 := dkwEps_anti ha (le_max_left na nb) (half_pos h0) (by linarith)
    have e2 := dkwEps_anti hb (le_max_right na nb) (half_pos h0) (by linarith)
    linarith
  · refine pValueOf_anti fun α h0 h1 h => lt_of_le_of_lt ?_ h
    have e1 := dkwEps_anti hm (min_le_left na nb) (half_pos h0) (by linarith)
    have e2 := dkwEps_anti hm (min_le_right na nb) (half_pos h0) (by linarith)
    linarith

/-- **§3.2.6.** With `n_a = n_b = n` the p-value of the test of `A =ᵈ B`, `min(p^≼, p^≽)`, is
`min(1, 4 exp(−n‖d‖∞²/2))` with `‖d‖∞ = max(‖d^+‖∞, ‖d^-‖∞)`. -/
theorem pValueOf_two_dkw {n Dp Dm : ℝ} (hn : 0 < n) (hp : 0 ≤ Dp) :
    pValueOf (fun α => 2 * dkwEps n (α / 2) < Dp ∨ 2 * dkwEps n (α / 2) < Dm) =
      min 1 (4 * exp (-(n * max Dp Dm ^ 2 / 2))) := by
  have : (fun α => 2 * dkwEps n (α / 2) < Dp ∨ 2 * dkwEps n (α / 2) < Dm) =
      fun α => 2 * dkwEps n (α / 2) < max Dp Dm := by
    funext α
    exact propext lt_max_iff.symm
  rw [this]
  exact pValueOf_dkw_eq hn (le_max_of_le_left hp)

/-- **Appendix B, nonemptiness.** Some level in `(0,1)` rejects iff `4 exp(−nD²/2) < 1`; a
positive `D` is not enough. -/
theorem exists_reject_dkw_iff {n D : ℝ} (hn : 0 < n) (hD : 0 ≤ D) :
    (∃ α, 0 < α ∧ α < 1 ∧ 2 * dkwEps n (α / 2) < D) ↔ 4 * exp (-(n * D ^ 2 / 2)) < 1 := by
  constructor
  · rintro ⟨α, h0, h1, h⟩
    exact ((two_dkwEps_half_lt_iff hn h0 (by linarith) hD).1 h).trans h1
  · intro h
    obtain ⟨α, hα1, hα2⟩ := exists_between h
    have h0 : 0 < α := lt_of_le_of_lt (by positivity) hα1
    exact ⟨α, h0, hα2, (two_dkwEps_half_lt_iff hn h0 (by linarith) hD).2 hα1⟩

/-- **Appendix B, nonemptiness fails.** With one observation per arm no level in `(0,1)` rejects,
even when `D = ‖d^+‖∞` takes its largest value `1`; the root of eq. (11) is then
`4 e^{−1/2} > 1`. -/
theorem never_rejects_one {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    ¬ ∃ α, 0 < α ∧ α < 1 ∧ 2 * dkwEps 1 (α / 2) < D := by
  rw [exists_reject_dkw_iff one_pos hD0, not_lt]
  have hD2 : D ^ 2 ≤ 1 := by nlinarith
  have h1 : exp (-(1 / 2 : ℝ)) ≤ exp (-(1 * D ^ 2 / 2)) := Real.exp_le_exp.2 (by linarith)
  have h2 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  linarith

/-- **Eq. (15).** With `n_a = n_b = n = 2 log(4/α)/r²`, the radius `2 ε_n(α/2)` of the band on
`d` equals `r`. -/
theorem dkw_radius_eq {α r : ℝ} (hα0 : 0 < α) (hα4 : α < 4) (hr : 0 < r) :
    2 * dkwEps (2 * Real.log (4 / α) / r ^ 2) (α / 2) = r := by
  have hlog : 0 < Real.log (4 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hlog' : Real.log (4 / α) ≠ 0 := hlog.ne'
  have hr' : r ≠ 0 := hr.ne'
  have h42 : 2 / (α / 2) = 4 / α := by rw [div_div_eq_mul_div]; ring
  unfold dkwEps
  rw [h42]
  have : Real.log (4 / α) / (2 * (2 * Real.log (4 / α) / r ^ 2)) = (r / 2) ^ 2 := by
    field_simp
  rw [this, Real.sqrt_sq (by positivity)]
  ring

/-- **Eq. (15), integer sample sizes.** Any `n ≥ 2 log(4/α)/r²` gives radius at most `r`. -/
theorem dkw_radius_le {α r n : ℝ} (hα0 : 0 < α) (hα4 : α < 4) (hr : 0 < r)
    (hn : 2 * Real.log (4 / α) / r ^ 2 ≤ n) : 2 * dkwEps n (α / 2) ≤ r := by
  have hlog : 0 < Real.log (4 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have h0 : 0 < 2 * Real.log (4 / α) / r ^ 2 := by positivity
  have := dkwEps_anti h0 hn (half_pos hα0) (by linarith)
  have := dkw_radius_eq hα0 hα4 hr
  linarith

/-! ### The time-uniform radius of eq. (19) -/

/-- The time-uniform radius of eq. (19), from Howard & Ramdas (2022, Theorem 2 with `m = 1`):
`ε_n(α) = 0.85 √((log log(en) + 0.8 log(1612/α))/n)`. -/
noncomputable def howardEps (n α : ℝ) : ℝ :=
  17 / 20 * √((Real.log (Real.log (exp 1 * n)) + 4 / 5 * Real.log (1612 / α)) / n)

/-- `log log(en) ≥ 0` for `n ≥ 1`. -/
lemma loglog_nonneg {n : ℝ} (hn : 1 ≤ n) : 0 ≤ Real.log (Real.log (exp 1 * n)) := by
  have hn0 : 0 < n := by linarith
  refine Real.log_nonneg ?_
  rw [Real.log_mul (Real.exp_pos 1).ne' hn0.ne', Real.log_exp]
  linarith [Real.log_nonneg hn]

/-- The root of `2 ε_n(α/2) = D` for the radius of eq. (19):
`3224 exp(−(n((D/2)/0.85)² − log log(en))/0.8)`. -/
noncomputable def howardRoot (n D : ℝ) : ℝ :=
  3224 * exp (-((n * (D / 2 / (17 / 20)) ^ 2 - Real.log (Real.log (exp 1 * n))) / (4 / 5)))

/-- The value printed in §3.3.1 for the sequential p-value with `n_a = n_b = n`:
`3624 / exp((n((D/2)/0.85)² − log log(en))/0.8)`. -/
noncomputable def printedSeq (n D : ℝ) : ℝ :=
  3624 * exp (-((n * (D / 2 / (17 / 20)) ^ 2 - Real.log (Real.log (exp 1 * n))) / (4 / 5)))

/-- The root computation behind `howardRoot`, for any `L ≥ 0` in place of `log log(en)`. -/
lemma two_mul_radius_lt_iff {n α D L : ℝ} (hn0 : 0 < n) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hD : 0 ≤ D) :
    2 * (17 / 20 * √((L + 4 / 5 * Real.log (3224 / α)) / n)) < D ↔
      3224 * exp (-((n * (D / 2 / (17 / 20)) ^ 2 - L) / (4 / 5))) < α := by
  have hlog : 0 < Real.log (3224 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hrhs : 3224 * exp (-((n * (D / 2 / (17 / 20)) ^ 2 - L) / (4 / 5))) < α ↔
      Real.log (3224 / α) < (n * (D / 2 / (17 / 20)) ^ 2 - L) / (4 / 5) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), ← div_lt_iff₀' hα0,
      Real.log_lt_iff_lt_exp (by positivity)]
  rw [hrhs]
  rcases eq_or_lt_of_le hD with rfl | hD'
  · have e : (n * (0 / 2 / (17 / 20) : ℝ) ^ 2 - L) / (4 / 5) = -(5 / 4 * L) := by ring
    rw [e]
    constructor
    · intro h
      exact absurd h (not_lt.2 (by positivity))
    · intro h
      linarith
  · have e1 : 2 * (17 / 20 * √((L + 4 / 5 * Real.log (3224 / α)) / n)) < D ↔
        √((L + 4 / 5 * Real.log (3224 / α)) / n) < D / 2 / (17 / 20) := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 17 / 20), lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      constructor <;> intro h <;> linarith
    rw [e1, Real.sqrt_lt' (by positivity), div_lt_iff₀ hn0,
      lt_div_iff₀ (by norm_num : (0 : ℝ) < 4 / 5)]
    constructor <;> intro h <;> linarith

/-- With equal sample sizes `n ≥ 1`, the two-sample radius `ε_n(α/2) + ε_n(α/2)` of eq. (19) is
below `D ≥ 0` iff `howardRoot n D < α`. -/
theorem two_howardEps_half_lt_iff {n α D : ℝ} (hn : 1 ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hD : 0 ≤ D) : 2 * howardEps n (α / 2) < D ↔ howardRoot n D < α := by
  have h16 : 1612 / (α / 2) = 3224 / α := by rw [div_div_eq_mul_div]; ring
  unfold howardEps howardRoot
  rw [h16]
  exact two_mul_radius_lt_iff (by linarith) hα0 hα1 (loglog_nonneg hn) hD

/-- **§3.3.1, corrected.** With `n_a = n_b = n ≥ 1` the sequential p-value of the test of
`A ≼ B` with the radius of eq. (19) is `min(1, 3224 exp(−(n((D/2)/0.85)² − log log(en))/0.8))`;
`3224 = 2 · 1612` because each arm uses the level `α/2`. -/
theorem pValueOf_howard_eq {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) :
    pValueOf (fun α => 2 * howardEps n (α / 2) < D) = min 1 (howardRoot n D) :=
  pValueOf_threshold (by unfold howardRoot; positivity) fun α h0 h1 =>
    two_howardEps_half_lt_iff hn h0 h1.le hD

/-- The printed constant `3624` multiplies the p-value by `3624/3224`. -/
theorem printedSeq_eq (n D : ℝ) : printedSeq n D = 3624 / 3224 * howardRoot n D := by
  unfold printedSeq howardRoot; ring

/-- **§3.3.1 as printed is not the p-value.** The printed closed form exceeds the root, so it is
conservative but is not the p-value of the test. -/
theorem howardRoot_lt_printedSeq (n D : ℝ) : howardRoot n D < printedSeq n D := by
  rw [printedSeq_eq]
  have : 0 < howardRoot n D := by unfold howardRoot; positivity
  linarith

/-- `exp(1/2) ≤ 2`, from `exp(−1/2) ≥ 1/2`. -/
lemma exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have h2 : exp (1 / 2 : ℝ) * exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_pos (1 / 2 : ℝ)
  nlinarith

/-- `log 1612 ≥ 5/4`, so `0.8 log(1612/α) ≥ 1` for `α ≤ 1`. -/
lemma one_le_four_fifths_log {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ 4 / 5 * Real.log (1612 / α) := by
  have h1 : Real.log 1612 ≤ Real.log (1612 / α) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα0]; nlinarith)
  have h2 : (5 / 4 : ℝ) ≤ Real.log 1612 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have e : exp (5 / 4 : ℝ) = exp (1 / 2) * exp (1 / 2) * exp (1 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h3 : exp (1 / 4 : ℝ) ≤ exp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
    have h4 := exp_half_le_two
    have h5 := Real.exp_pos (1 / 4 : ℝ)
    have h6 := Real.exp_pos (1 / 2 : ℝ)
    rw [e]
    have : exp (1 / 2 : ℝ) * exp (1 / 2) ≤ 2 * 2 := mul_le_mul h4 h4 h6.le (by norm_num)
    nlinarith
  linarith

/-- The radius of eq. (19), squared and rescaled, is nonincreasing in `n ≥ 1` when the level term
`c` is at least `1`: `(log log(em) + c)/m ≤ (log log(en) + c)/n` for `1 ≤ n ≤ m`. -/
lemma loglog_div_anti {n m c : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hc : 1 ≤ c) :
    (Real.log (Real.log (exp 1 * m)) + c) / m ≤ (Real.log (Real.log (exp 1 * n)) + c) / n := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (hn.trans hnm)
  have hen : Real.log (exp 1 * n) = 1 + Real.log n := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hn0.ne', Real.log_exp]
  have hem : Real.log (exp 1 * m) = 1 + Real.log m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm0.ne', Real.log_exp]
  rw [hen, hem]
  have hp : 0 < 1 + Real.log n := by linarith
  have hpm : 0 < 1 + Real.log m := by linarith
  have hLn0 : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith)
  have hlmn : Real.log n ≤ Real.log m := Real.log_le_log hn0 hnm
  -- `log(1 + log m) − log(1 + log n) ≤ log m − log n`
  have h1 : Real.log (1 + Real.log m) - Real.log (1 + Real.log n) ≤
      Real.log m - Real.log n := by
    rw [← Real.log_div hpm.ne' hp.ne']
    have hq := Real.log_le_sub_one_of_pos (div_pos hpm hp)
    have : (1 + Real.log m) / (1 + Real.log n) - 1 ≤ Real.log m - Real.log n := by
      rw [div_sub_one hp.ne']
      calc (1 + Real.log m - (1 + Real.log n)) / (1 + Real.log n)
          = (Real.log m - Real.log n) / (1 + Real.log n) := by ring
        _ ≤ Real.log m - Real.log n := div_le_self (by linarith) (by linarith)
    linarith
  -- `log m − log n ≤ (m − n)/n`
  have h2 : Real.log m - Real.log n ≤ (m - n) / n := by
    rw [← Real.log_div hm0.ne' hn0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
    have e : m / n - 1 = (m - n) / n := div_sub_one hn0.ne'
    linarith
  have h3 : n * (Real.log (1 + Real.log m) - Real.log (1 + Real.log n)) ≤ m - n :=
    calc n * (Real.log (1 + Real.log m) - Real.log (1 + Real.log n))
        ≤ n * ((m - n) / n) := mul_le_mul_of_nonneg_left (h1.trans h2) hn0.le
      _ = m - n := by field_simp
  have h4 : n * Real.log (1 + Real.log n) ≤ m * Real.log (1 + Real.log n) :=
    mul_le_mul_of_nonneg_right hnm hLn0
  have h5 : m - n ≤ c * (m - n) := le_mul_of_one_le_left (by linarith) hc
  rw [div_le_div_iff₀ hm0 hn0]
  nlinarith

/-- **The radius of eq. (19) is nonincreasing in `n ≥ 1`** for `α ≤ 1`, so the sandwich of
§3.3.1 holds. Proof: `log log(em) − log log(en) ≤ (m − n)/n` and `0.8 log(1612/α) ≥ 1`. -/
theorem howardEps_anti {n m α : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    howardEps m α ≤ howardEps n α := by
  unfold howardEps
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (loglog_div_anti hn hnm (one_le_four_fifths_log hα0 hα1))) (by norm_num)

/-- **§3.3.1, the sandwich.** For sample sizes `n_a, n_b ≥ 1` the sequential p-value with the
radius of eq. (19) lies between `p_{max(n_a,n_b)}(D)` and `p_{min(n_a,n_b)}(D)`, with
`p_n(D) = min(1, howardRoot n D)`. -/
theorem pValueOf_sandwich_howard {na nb D : ℝ} (ha : 1 ≤ na) (hb : 1 ≤ nb) (hD : 0 ≤ D) :
    min 1 (howardRoot (max na nb) D) ≤
        pValueOf (fun α => howardEps na (α / 2) + howardEps nb (α / 2) < D) ∧
      pValueOf (fun α => howardEps na (α / 2) + howardEps nb (α / 2) < D) ≤
        min 1 (howardRoot (min na nb) D) := by
  have hm : 1 ≤ min na nb := le_min ha hb
  have hM : 1 ≤ max na nb := le_max_of_le_left ha
  rw [← pValueOf_howard_eq hM hD, ← pValueOf_howard_eq hm hD]
  constructor
  · refine pValueOf_anti fun α h0 h1 h => lt_of_le_of_lt ?_ h
    have e1 := howardEps_anti ha (le_max_left na nb) (half_pos h0) (by linarith)
    have e2 := howardEps_anti hb (le_max_right na nb) (half_pos h0) (by linarith)
    linarith
  · refine pValueOf_anti fun α h0 h1 h => lt_of_le_of_lt ?_ h
    have e1 := howardEps_anti hm (min_le_left na nb) (half_pos h0) (by linarith)
    have e2 := howardEps_anti hm (min_le_right na nb) (half_pos h0) (by linarith)
    linarith

end LindonSandenShirikian
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonSandenShirikian

@[deprecated (since := "2026-12-13")] alias printed12 := printedPValue
@[deprecated (since := "2026-12-13")] alias printed12_mul_two := printedPValue_mul_two
@[deprecated (since := "2026-12-13")] alias not_reject_at_printed12 := not_reject_at_printedPValue

end ExperimentLib.LindonSandenShirikian
