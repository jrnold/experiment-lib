/-
The fixed-`n` probability statements of §3.2 (Lindon, Sanden & Shirikian, arXiv:2205.14762v2),
from the DKW inequality.

Each statement `P[A] ≥ 1 − α` of the paper is written as `μ{not A} ≤ α`, which avoids
measurability side conditions: under a probability measure the two agree for measurable `A`, and
the second is the stronger one otherwise (`μ` is an outer measure).

* `DKW` (**eq. (4)**): the Dvoretzky–Kiefer–Wolfowitz inequality with Massart's constant, taken as
  a hypothesis on the empirical distribution functions (Massart 1990). `IID.lean` proves it for
  i.i.d. data (`dkw_iid`).
* `band_fail_le` (**eq. (5)**): the band of eq. (6) fails with probability at most `α`.
* `two_band_fail_le` (**eq. (8)**): both bands at level `α/2` hold except with probability `α`,
  by a union bound; no independence between the arms is needed.
* `of_bands`: every conclusion that holds on the two-band event fails with probability at most
  `α`. `measure_diff_band_fail_le`, `measure_sup_inf_band_fail_le`, `measure_supNorm_band_fail_le`
  (corrected `l`), `measure_diffL_pos_le`, `measure_diffU_neg_le`, `twoSided_typeI` (§3.2.6),
  `measure_abs_band_fail_le` are its instances.
* `pValueOf_valid` (**Theorem 3.4**, the p-value): a nested family of level-`α` tests of size at
  most `α` has a valid p-value, `μ{p ≤ s} ≤ s`; `measure_pValue_le` applies it to the test of
  `A ≼ B`.
* `pValueOf_root` (**Theorem 3.4**, eq. (11)): for any sample sizes the p-value is
  `min(1, α*)` where `α*` is the root of `ε_{n_a}(α/2) + ε_{n_b}(α/2) = ‖d^+‖∞`.
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.Bands
public import ExperimentLib.Papers.LindonSandenShirikian.PValue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory Set

namespace ExperimentLib
namespace LindonSandenShirikian

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### The DKW inequality and the bands of eqs. (5) and (8) -/

/-- **Eq. (4)**, the DKW inequality with Massart's constant, as a hypothesis on empirical
distribution functions `Fn n ω` (after `n` observations) and the true `F`:
`P(‖F_n − F‖∞ > ε) ≤ 2 exp(−2nε²)` for every `n ≥ 1` and `ε > 0`. -/
def DKW (μ : Measure Ω) (Fn : ℕ → Ω → X → ℝ) (F : X → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
    μ {ω | ¬ Within (Fn n ω) F ε} ≤ ENNReal.ofReal (2 * Real.exp (-2 * n * ε ^ 2))

/-- **Eq. (5).** With `ε_n(α)` of eq. (6), the band `F_n^l ≤ F ≤ F_n^u` fails with probability at
most `α`. -/
theorem band_fail_le {Fn : ℕ → Ω → X → ℝ} {F : X → ℝ} (h : DKW μ Fn F) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    μ {ω | ¬ Within (Fn n ω) F (dkwEps n α)} ≤ ENNReal.ofReal α := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := h n hn (dkwEps n α) (dkwEps_pos hn' hα0 hα2)
  rwa [two_mul_exp_dkwEps hn' hα0 hα2.le] at this

/-- The union bound for two events. -/
lemma measure_not_and_le {P Q : Ω → Prop} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : μ {ω | ¬ P ω} ≤ ENNReal.ofReal a) (hQ : μ {ω | ¬ Q ω} ≤ ENNReal.ofReal b) :
    μ {ω | ¬ (P ω ∧ Q ω)} ≤ ENNReal.ofReal (a + b) := by
  have hsub : {ω | ¬ (P ω ∧ Q ω)} ⊆ {ω | ¬ P ω} ∪ {ω | ¬ Q ω} := by
    intro ω hω
    by_cases hp : P ω
    · exact Or.inr fun hq => hω ⟨hp, hq⟩
    · exact Or.inl hp
  calc μ {ω | ¬ (P ω ∧ Q ω)} ≤ μ ({ω | ¬ P ω} ∪ {ω | ¬ Q ω}) := measure_mono hsub
    _ ≤ μ {ω | ¬ P ω} + μ {ω | ¬ Q ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b := add_le_add hP hQ
    _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha hb).symm

/-- The two-band event of eq. (8) at level `α`: `‖F_{n_a} − F_a‖∞ ≤ ε_{n_a}(α/2)` and
`‖F_{n_b} − F_b‖∞ ≤ ε_{n_b}(α/2)`. -/
def BothWithin (Ga Gb : Ω → X → ℝ) (Fa Fb : X → ℝ) (na nb α : ℝ) (ω : Ω) : Prop :=
  Within (Ga ω) Fa (dkwEps na (α / 2)) ∧ Within (Gb ω) Fb (dkwEps nb (α / 2))

/-- **Eq. (8).** The two bands at level `α/2` hold together except with probability `α`. The
proof is a union bound; the arms need not be independent. -/
theorem two_band_fail_le {Fan Fbn : ℕ → Ω → X → ℝ} {Fa Fb : X → ℝ} (ha : DKW μ Fan Fa)
    (hb : DKW μ Fbn Fb) {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) {α : ℝ} (hα0 : 0 < α)
    (hα4 : α < 4) :
    μ {ω | ¬ BothWithin (Fan na) (Fbn nb) Fa Fb na nb α ω} ≤ ENNReal.ofReal α := by
  have h := measure_not_and_le (μ := μ) (half_pos hα0).le (half_pos hα0).le
    (band_fail_le ha hna (half_pos hα0) (by linarith))
    (band_fail_le hb hnb (half_pos hα0) (by linarith))
  rwa [add_halves] at h

/-- Every conclusion that holds on an event of probability at least `1 − α` fails with probability
at most `α`. -/
lemma of_bands {P Q : Ω → Prop} {c : ENNReal} (hPQ : ∀ ω, P ω → Q ω)
    (h : μ {ω | ¬ P ω} ≤ c) : μ {ω | ¬ Q ω} ≤ c := by
  refine le_trans (measure_mono ?_) h
  intro ω hω hP
  exact hω (hPQ ω hP)

section TwoSample

variable {Fan Fbn : ℕ → Ω → X → ℝ} {Fa Fb : X → ℝ} {na nb : ℕ} {α : ℝ}

/-- **Proposition 3.1 (eq. (9)).** `d^l ≤ F_b − F_a ≤ d^u` everywhere, except with probability
at most `α`. -/
theorem measure_diff_band_fail_le (ha : DKW μ Fan Fa) (hb : DKW μ Fbn Fb) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hα0 : 0 < α) (hα4 : α < 4) :
    μ {ω | ¬ ∀ x, diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x ≤
        Fb x - Fa x ∧
      Fb x - Fa x ≤ diffU (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x} ≤
      ENNReal.ofReal α :=
  of_bands (fun _ hω x => diffL_le_diff_le_diffU hω.1 hω.2 hFa hFb x)
    (two_band_fail_le ha hb hna hnb hα0 hα4)

/-- **Corollary 3.2.** The intervals `[sup d^l, sup d^u]` and `[inf d^l, inf d^u]` cover
`sup d` and `inf d`, except with probability at most `α`. -/
theorem measure_sup_inf_band_fail_le (ha : DKW μ Fan Fa) (hb : DKW μ Fbn Fb) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hα0 : 0 < α) (hα4 : α < 4) :
    μ {ω | ¬ ((((⨆ x, diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x) ≤
          ⨆ x, (Fb x - Fa x)) ∧
        (⨆ x, (Fb x - Fa x)) ≤
          ⨆ x, diffU (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x) ∧
      (((⨅ x, diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x) ≤
          ⨅ x, (Fb x - Fa x)) ∧
        (⨅ x, (Fb x - Fa x)) ≤
          ⨅ x, diffU (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x))} ≤
      ENNReal.ofReal α :=
  of_bands (fun _ hω => ⟨ciSup_diff_mem hω.1 hω.2 hFa hFb, ciInf_diff_mem hω.1 hω.2 hFa hFb⟩)
    (two_band_fail_le ha hb hna hnb hα0 hα4)

/-- **Corollary 3.3 (eq. (10)), corrected.** With `l = max(0, sup d^l, −inf d^u)` and
`u = max(|inf d^l|, |sup d^u|)`, `l ≤ ‖F_b − F_a‖∞ ≤ u` except with probability at most `α`.
The printed `l = max(|inf d^u|, |sup d^l|)` fails (`supNorm_lt_normLowPrinted`,
`normLowPrinted_never_covers`). -/
theorem measure_supNorm_band_fail_le [Nonempty X] (ha : DKW μ Fan Fa) (hb : DKW μ Fbn Fb)
    (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hα0 : 0 < α) (hα4 : α < 4) :
    μ {ω | ¬ (normLow (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) ≤
        supNorm (fun x => Fb x - Fa x) ∧
      supNorm (fun x => Fb x - Fa x) ≤
        normUp (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)))} ≤
      ENNReal.ofReal α :=
  of_bands (fun _ hω => supNorm_mem hω.1 hω.2 hFa hFb) (two_band_fail_le ha hb hna hnb hα0 hα4)

/-- **Theorem 3.4, validity.** Under `F_a ≥ F_b` (`A ≼ B`) the test that rejects when some
`d^l(α, x) > 0` has size at most `α`. -/
theorem measure_diffL_pos_le (ha : DKW μ Fan Fa) (hb : DKW μ Fbn Fb) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (h0 : ∀ x, Fb x ≤ Fa x) (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hα0 : 0 < α)
    (hα4 : α < 4) :
    μ {ω | ∃ x, 0 < diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x} ≤
      ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (two_band_fail_le ha hb hna hnb hα0 hα4)
  rintro ω ⟨x, hx⟩ hω
  exact absurd hx (not_lt.2 (diffL_nonpos_of_null hω.1 hω.2 hFa hFb h0 x))

/-- **Corollary 3.5, validity.** Under `F_a ≤ F_b` (`A ≽ B`) the test that rejects when some
`d^u(α, x) < 0` has size at most `α`. -/
theorem measure_diffU_neg_le (ha : DKW μ Fan Fa) (hb : DKW μ Fbn Fb) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (h0 : ∀ x, Fa x ≤ Fb x) (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hα0 : 0 < α)
    (hα4 : α < 4) :
    μ {ω | ∃ x, diffU (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x < 0} ≤
      ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (two_band_fail_le ha hb hna hnb hα0 hα4)
  rintro ω ⟨x, hx⟩ hω
  exact absurd hx (not_lt.2 (diffU_nonneg_of_null hω.1 hω.2 hFa hFb h0 x))

/-- **§3.2.6, validity.** Under `F_a = F_b` the test that rejects when `sup d^l > 0` or
`inf d^u < 0` has size at most `α`, with no Bonferroni correction: both one-sided tests reject
only off the same two-band event. -/
theorem twoSided_typeI (ha : DKW μ Fan Fa) (hb : DKW μ Fbn Fb) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (h0 : ∀ x, Fa x = Fb x) (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hα0 : 0 < α)
    (hα4 : α < 4) :
    μ {ω | ∃ x, 0 < diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x ∨
        diffU (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x < 0} ≤
      ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (two_band_fail_le ha hb hna hnb hα0 hα4)
  intro ω hrej hω
  exact not_reject_two_of_null hω.1 hω.2 hFa hFb h0 hrej

/-- **Eq. (23).** The band on `|d|`: `g(d^u, d^l) ≤ |F_b − F_a| ≤ max(|d^u|, |d^l|)` everywhere,
except with probability at most `α`. -/
theorem measure_abs_band_fail_le (ha : DKW μ Fan Fa) (hb : DKW μ Fbn Fb) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hα0 : 0 < α) (hα4 : α < 4) :
    μ {ω | ¬ ∀ x,
      absLow (diffU (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x)
          (diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x) ≤
        |Fb x - Fa x| ∧
      |Fb x - Fa x| ≤
        max |diffU (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x|
          |diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x|} ≤
      ENNReal.ofReal α :=
  of_bands (fun _ hω x => abs_diff_mem hω.1 hω.2 hFa hFb x)
    (two_band_fail_le ha hb hna hnb hα0 hα4)

end TwoSample

/-! ### The p-value of Theorem 3.4 -/

/-- **A nested family of tests has a valid p-value.** If a test that rejects at `α` rejects at
every larger level below `cap ≤ 1`, and each level-`α` test with `α < cap` rejects with
probability at most `α`, then `μ{∃ i, p_i ≤ s} ≤ s` for `s < cap`, where `p_i` is the p-value of
the family at index `i` (a sample size, a pair of sample sizes, or a time). -/
theorem pValueOf_valid {ι : Type*} {rej : ℝ → ι → Ω → Prop} {cap : ℝ} (hcap : cap ≤ 1)
    (hmono : ∀ ω i α β, 0 < α → α ≤ β → β < 1 → rej α i ω → rej β i ω)
    (hsize : ∀ α, 0 < α → α < cap → μ {ω | ∃ i, rej α i ω} ≤ ENNReal.ofReal α)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < cap) :
    μ {ω | ∃ i, pValueOf (fun α => rej α i ω) ≤ s} ≤ ENNReal.ofReal s := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set s' := min (s + ε) ((s + cap) / 2) with hs'
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hss' : s < s' := lt_min (by linarith) (by linarith)
  have hs'cap : s' < cap := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hs'ε : s' ≤ s + ε := min_le_left _ _
  have hsub : {ω | ∃ i, pValueOf (fun α => rej α i ω) ≤ s} ⊆ {ω | ∃ i, rej s' i ω} := by
    rintro ω ⟨i, hi⟩
    exact ⟨i, rej_of_pValueOf_lt (fun α β h0 hαβ hβ hr => hmono ω i α β h0 hαβ hβ hr)
      (by linarith) (lt_of_le_of_lt hi hss')⟩
  calc μ {ω | ∃ i, pValueOf (fun α => rej α i ω) ≤ s}
      ≤ μ {ω | ∃ i, rej s' i ω} := measure_mono hsub
    _ ≤ ENNReal.ofReal s' := hsize s' (by linarith) hs'cap
    _ ≤ ENNReal.ofReal (s + ε) := ENNReal.ofReal_le_ofReal hs'ε
    _ = ENNReal.ofReal s + ε := by
        rw [ENNReal.ofReal_add hs0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Theorem 3.4, the p-value is valid.** Under `F_a ≥ F_b` the p-value
`p = inf {α ∈ (0,1) : some d^l(α, x) > 0}` (eq. (24), `1` if no level rejects) satisfies
`μ{p ≤ s} ≤ s` for every `s ∈ [0, 1)`. -/
theorem measure_pValue_le {Fan Fbn : ℕ → Ω → X → ℝ} {Fa Fb : X → ℝ} (ha : DKW μ Fan Fa)
    (hb : DKW μ Fbn Fb) (hFa : UnitValued Fa) (hFb : UnitValued Fb)
    (hnull : ∀ x, Fb x ≤ Fa x) {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    μ {ω | pValueOf (fun α =>
      ∃ x, 0 < diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x) ≤ s} ≤
      ENNReal.ofReal s := by
  have hna' : (0 : ℝ) ≤ na := Nat.cast_nonneg na
  have hnb' : (0 : ℝ) ≤ nb := Nat.cast_nonneg nb
  have hmono : ∀ ω (_ : Unit) (α β : ℝ), 0 < α → α ≤ β → β < 1 →
      (∃ x, 0 < diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x) →
      ∃ x, 0 < diffL (Fan na ω) (Fbn nb ω) (dkwEps na (β / 2)) (dkwEps nb (β / 2)) x := by
    rintro ω - α β h0 hαβ - ⟨x, hx⟩
    refine ⟨x, lt_of_lt_of_le hx (diffL_anti_eps ?_ ?_ x)⟩
    · exact dkwEps_anti_level hna' (half_pos h0) (by linarith)
    · exact dkwEps_anti_level hnb' (half_pos h0) (by linarith)
  have hsize : ∀ α : ℝ, 0 < α → α < 1 → μ {ω | ∃ _ : Unit,
      ∃ x, 0 < diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x} ≤
      ENNReal.ofReal α := by
    intro α h0 h1
    refine le_trans (measure_mono ?_)
      (measure_diffL_pos_le ha hb hFa hFb hnull hna hnb h0 (by linarith))
    rintro ω ⟨-, hω⟩
    exact hω
  have key := pValueOf_valid (μ := μ) (ι := Unit)
    (rej := fun α _ ω =>
      ∃ x, 0 < diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x)
    le_rfl hmono hsize hs0 hs1
  refine le_trans (measure_mono ?_) key
  intro ω hω
  exact ⟨(), hω⟩

/-- **Theorem 3.4, eq. (11).** For any sample sizes, the p-value is `min(1, α*)` where `α* > 0`
is the root of `ε_{n_a}(α/2) + ε_{n_b}(α/2) = D`, `D = ‖d^+‖∞` (the paper says "the root"; the
`min` with `1` is needed because the root can exceed `1`). -/
theorem pValueOf_root {na nb D αs : ℝ} (ha : 0 < na) (hb : 0 < nb) (h0 : 0 < αs)
    (hroot : dkwEps na (αs / 2) + dkwEps nb (αs / 2) = D) :
    pValueOf (fun α => dkwEps na (α / 2) + dkwEps nb (α / 2) < D) = min 1 αs := by
  refine pValueOf_threshold h0.le fun α hα0 hα1 => ?_
  rw [← hroot]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have e1 := dkwEps_anti_level ha.le (half_pos hα0) (by linarith : α / 2 ≤ αs / 2)
    have e2 := dkwEps_anti_level hb.le (half_pos hα0) (by linarith : α / 2 ≤ αs / 2)
    linarith
  · intro h
    have e1 := dkwEps_strictAnti ha (half_pos h0) (by linarith : αs / 2 < α / 2) (by linarith)
    have e2 := dkwEps_strictAnti hb (half_pos h0) (by linarith : αs / 2 < α / 2) (by linarith)
    linarith

end LindonSandenShirikian
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonSandenShirikian

@[deprecated (since := "2026-12-13")] alias prop31_prob := measure_diff_band_fail_le
@[deprecated (since := "2026-12-13")] alias cor32_prob := measure_sup_inf_band_fail_le
@[deprecated (since := "2026-12-13")] alias cor33_prob := measure_supNorm_band_fail_le
@[deprecated (since := "2026-12-13")] alias thm34_typeI := measure_diffL_pos_le
@[deprecated (since := "2026-12-13")] alias cor35_typeI := measure_diffU_neg_le
@[deprecated (since := "2026-12-13")] alias eq23_prob := measure_abs_band_fail_le
@[deprecated (since := "2026-12-13")] alias thm34_pValue_valid := measure_pValue_le

end ExperimentLib.LindonSandenShirikian
