module

public import ExperimentLib.Economics.Market.Continuum.Ordered
public import ExperimentLib.Papers.GaoKroer.Interval

/-!
# Linear values on an interval: Sections 4.1 and 4.2

Buyers have values `c i θ + d i`. On `[0, 1]` with `c i / 2 + d i = 1`, sorting buyers by `d i` in
descending order sorts them by likelihood ratio, so
`ExperimentLib.Economics.Market.Continuum.Ordered` gives consecutive pieces directly.

## Main definitions

* `lin c d`: the values `c i θ + d i`.
* `IsConicRep`: the linear and quadratic constraints of Theorem 4.
* `lam`, `cHat`, `dHat`: the normalization of Theorem 5.

## Main results

* `exists_cuts_lin`: Lemma 7.
* `mem_utilitySet_iff_conicRep`: Theorem 4, the equivalence.
* `IsConicRep.mem_Icc`: its last sentence, for distinct intercepts;
  `conicRep_bounds_counterexample` for ties.
* `utilitySet_eq_image`: Theorem 5. `greedy_partition`: Algorithm 1.
* `mem_utilitySet_two_iff`, `convexHull_parabola`: Example 2.

## References

* [gao2021infinite]
-/

open MeasureTheory Finset Filter ExperimentLib.Economics.Continuum

@[expose] public section

namespace ExperimentLib.GaoKroer

/-- [Linear values](goal) `c i θ + d i`. -/
def lin {n : ℕ} (c d : Fin n → ℝ) (i : Fin n) (θ : ℝ) : ℝ := c i * θ + d i

/-- Assumption 1: [the values `c i θ + d i` are nonnegative on `[0, 1]`, integrate to one, and have
strictly decreasing intercepts in `[0, 2]`](goal). -/
structure IsNormalizedLinear {n : ℕ} (c d : Fin n → ℝ) : Prop where
  nonneg : ∀ i, ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lin c d i θ
  normalized : ∀ i, c i / 2 + d i = 1
  mem_Icc : ∀ i, d i ∈ Set.Icc (0 : ℝ) 2
  strictAnti : StrictAnti d

/-! ### Normalized linear values on `[0, 1]` -/

/-- A normalized linear value with intercept in `[0, 2]` is positive inside `(0, 1)`. -/
theorem lin_pos {c d θ : ℝ} (hn : c / 2 + d = 1) (h0 : 0 ≤ d) (h2 : d ≤ 2)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : 0 < c * θ + d := by
  obtain ⟨h3, h4⟩ := hθ
  have e : c * θ + d = d * (1 - θ) + (2 - d) * θ := by
    rw [show c = 2 * (1 - d) by linarith]; ring
  rw [e]
  rcases h0.eq_or_lt with h | h
  · subst h; linarith
  · have := mul_pos h (sub_pos.2 h4)
    have := mul_nonneg (sub_nonneg.2 h2) h3.le
    linarith

/-- [Sorting normalized linear values by descending intercept](hyp:hs) [sorts them by likelihood
ratio](goal). -/
theorem isRatioOrdered_lin {n : ℕ} {c d : Fin n → ℝ} (hn : ∀ i, c i / 2 + d i = 1)
    (hs : Antitone d) : IsRatioOrdered (lin c d) 0 1 := by
  intro i j hij θ _ θ' _ hle
  have e : lin c d i θ * lin c d j θ' - lin c d i θ' * lin c d j θ =
      2 * ((d i - d j) * (θ' - θ)) := by
    simp only [lin, show ∀ k, c k = 2 * (1 - d k) from fun k => by linarith [hn k]]
    ring
  have := mul_nonneg (sub_nonneg.2 (hs hij.le)) (sub_nonneg.2 hle)
  linarith

theorem setIntegral_lin {n : ℕ} (c d : Fin n → ℝ) (i : Fin n) {a b : ℝ} (hab : a ≤ b) :
    ∫ θ in Set.Icc a b, lin c d i θ = c i / 2 * (b ^ 2 - a ^ 2) + d i * (b - a) :=
  setIntegral_linear hab _ _

variable {m : ℕ} {c d u : Fin (m + 1) → ℝ}

/-- **Lemma 7.** For normalized linear values with [descending intercepts](hyp:hs) in
[`[0, 2]`](hyp:h0,h2), [any feasible utilities](hyp:hu) can be met by consecutive pieces:
[there are `0 = a₀ ≤ ⋯ ≤ aₙ = 1` with `v i ([a_{i-1}, a_i]) ≥ u i`](goal). -/
theorem exists_cuts_lin (hn : ∀ i, c i / 2 + d i = 1) (hs : Antitone d) (h0 : ∀ i, 0 ≤ d i)
    (h2 : ∀ i, d i ≤ 2) (hu : u ∈ utilitySet (interval 0 1) (lin c d)) :
    ∃ a : Fin (m + 2) → ℝ, Monotone a ∧ a 0 = 0 ∧ a (Fin.last _) = 1 ∧
      ∀ i, u i ≤ ∫ θ in Set.Icc (a i.castSucc) (a i.succ), lin c d i θ :=
  ((mem_utilitySet_iff_cuts zero_le_one (fun _ => integrable_linear _ _ _ _)
    (fun i _ hθ => lin_pos (hn i) (h0 i) (h2 i) hθ) (isRatioOrdered_lin hn hs)).1 hu).2

/-! ### Theorem 4 -/

/-- [The constraints of Theorem 4](goal) for `m + 1` buyers and `m` cuts, numbered from 0. The
paper's three lines `u₁ ≤ z₁`, `u_i ≤ z_i + w_{i-1}`, `u_n ≤ 1 + w_{n-1}` are the single line
`u i ≤ z i + w (i - 1)` with `z m = 1` and `w (-1) = 0`; the two equations are the rows of
`G_i (s_i, t_i) = (z_i, w_i)`. -/
structure IsConicRep (c d u : Fin (m + 1) → ℝ) (z w s t : Fin m → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  le : ∀ i, u i ≤ (Fin.snoc z 1 : Fin (m + 1) → ℝ) i + (Fin.cons 0 w : Fin (m + 1) → ℝ) i
  z_eq : ∀ i, z i = d i.castSucc * s i + c i.castSucc / 2 * t i
  w_eq : ∀ i, w i = -d i.succ * s i + -(c i.succ / 2) * t i
  epigraph : ∀ i, s i ^ 2 ≤ t i
  z_mem : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1
  w_mem : ∀ i, w i ∈ Set.Icc (-1 : ℝ) 0
  sum_nonneg : ∀ i, 0 ≤ z i + w i

/-- The value of `[0, a]` at normalized linear values with intercept `d`. -/
def cum (d a : ℝ) : ℝ := d * a + (1 - d) * a ^ 2

theorem cum_mem {d a : ℝ} (h0 : 0 ≤ d) (h2 : d ≤ 2) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    cum d a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h3, h4⟩ := ha
  have h5 : cum d a = d * (a * (1 - a)) + a ^ 2 := by rw [cum]; ring
  have h6 : 1 - cum d a = (2 - d) * (a * (1 - a)) + (1 - a) ^ 2 := by rw [cum]; ring
  have h7 := mul_nonneg h3 (sub_nonneg.2 h4)
  constructor
  · rw [h5]; have := mul_nonneg h0 h7; positivity
  · have := mul_nonneg (sub_nonneg.2 h2) h7
    nlinarith [sq_nonneg (1 - a)]

theorem le_of_cum_le {d a b : ℝ} (h0 : 0 ≤ d) (h2 : d ≤ 2) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : cum d a ≤ cum d b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hp := lin_pos (c := 2 * (1 - d)) (d := d) (θ := (a + b) / 2) (by ring) h0 h2
    ⟨by linarith [hb.1], by linarith [ha.2]⟩
  have e : cum d a - cum d b = (a - b) * (2 * (1 - d) * ((a + b) / 2) + d) := by
    simp only [cum]; ring
  have := mul_pos (sub_pos.2 hlt) hp
  linarith

theorem setIntegral_lin_eq_cum (hn : ∀ i, c i / 2 + d i = 1) (i : Fin (m + 1)) {a b : ℝ}
    (hab : a ≤ b) : ∫ θ in Set.Icc a b, lin c d i θ = cum (d i) b - cum (d i) a := by
  rw [setIntegral_lin _ _ _ hab, show c i / 2 = 1 - d i by linarith [hn i], cum, cum]
  ring

/-- The scalar fact behind the converse of Theorem 4: a point `(s, t)` above the parabola can be
replaced by a point of the parabola that [gives the next buyer the same value](hyp:he) and
[this buyer at least as much](goal). -/
theorem le_cum_of_epigraph {d d' a s t : ℝ} (hd : d' ≤ d) (h0 : 0 ≤ d') (h2 : d ≤ 2)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hst : s ^ 2 ≤ t)
    (hz : 0 ≤ (d * s + (1 - d) * t) - (d' * s + (1 - d') * t))
    (he : cum d' a = d' * s + (1 - d') * t) : d * s + (1 - d) * t ≤ cum d a := by
  rcases hd.eq_or_lt with rfl | hd
  · exact he.ge
  have hts : t ≤ s := by nlinarith
  have hs0 : 0 ≤ s := (sq_nonneg s).trans (hst.trans hts)
  have hs1 : s ≤ 1 := by nlinarith
  obtain ⟨ha0, ha1⟩ := ha
  simp only [cum] at he ⊢
  -- it is enough that `s - t ≤ a - a ^ 2`
  suffices h : s - t ≤ a - a ^ 2 by nlinarith
  by_contra hlt
  push Not at hlt
  rcases le_or_gt d' 1 with h1 | h1
  · -- a convex combination of `a - s < a ^ 2 - t` vanishes
    have h3 : a - s ≤ 0 := by
      by_contra h; push Not at h
      nlinarith [mul_nonneg h0 h.le, mul_nonneg (sub_nonneg.2 h1) (h.le.trans (by linarith :
        a - s ≤ a ^ 2 - t)), mul_nonneg (sub_nonneg.2 h1) h.le]
    have h4 : a ^ 2 ≤ t := by nlinarith
    have h5 : d' * (a - s) + (1 - d') * (a ^ 2 - t) = 0 := by linarith
    have h6 := mul_nonneg h0 (sub_nonneg.2 (by linarith : a ≤ s))
    have h7 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4)
    have h8 : d' * (s - a) = 0 := by linarith
    rcases mul_eq_zero.1 h8 with h9 | h9
    · subst h9
      have : a ^ 2 = t := by linarith
      nlinarith
    · nlinarith
  · have h3 : 0 < a ^ 2 - t := by
      by_contra h; push Not at h
      nlinarith
    have h4 : a - s ≤ (a - s) * (a + s) := by nlinarith
    have h5 : d' * (a - s) = (d' - 1) * (a ^ 2 - t) := by linarith
    have h6 : 0 < a - s := by
      by_contra h; push Not at h
      nlinarith [mul_pos (sub_pos.2 h1) h3]
    have h7 : d' * (a - s) ≤ (d' - 1) * ((a - s) * (a + s)) := by
      rw [h5]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h8 : d' ≤ (d' - 1) * (a + s) := by
      refine le_of_mul_le_mul_right ?_ h6
      linarith
    nlinarith

/-- **Theorem 4, with bounds.** For normalized linear values with [descending intercepts](hyp:hs) in
[`[0, 2]`](hyp:h0,h2), [a feasible utility vector satisfies the constraints of Theorem 4 with all
`s i` and `t i` in `[0, 1]`](goal). -/
theorem exists_conicRep (hn : ∀ i, c i / 2 + d i = 1) (hs : Antitone d) (h0 : ∀ i, 0 ≤ d i)
    (h2 : ∀ i, d i ≤ 2) (hu : u ∈ utilitySet (interval 0 1) (lin c d)) :
    ∃ z w s t : Fin m → ℝ, IsConicRep c d u z w s t ∧
      ∀ i, s i ∈ Set.Icc (0 : ℝ) 1 ∧ t i ∈ Set.Icc (0 : ℝ) 1 := by
  have hu0 : ∀ i, 0 ≤ u i := utilitySet_nonneg (fun i => by
    filter_upwards [ae_mem_Ioo 0 1] with θ hθ using (lin_pos (hn i) (h0 i) (h2 i) hθ).le) hu
  obtain ⟨a, ha, ha0, ha1, hle⟩ := exists_cuts_lin hn hs h0 h2 hu
  have hmem (i) : a i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ha0 ▸ ha (Fin.zero_le i), ha1 ▸ ha (Fin.le_last i)⟩
  set b : Fin m → ℝ := fun i => a i.succ.castSucc with hb
  refine ⟨fun i => cum (d i.castSucc) (b i), fun i => -cum (d i.succ) (b i), b,
    fun i => b i ^ 2, ⟨hu0, fun i => ?_, fun i => ?_, fun i => ?_, fun i => le_rfl,
      fun i => cum_mem (h0 _) (h2 _) (hmem _), fun i => ?_, fun i => ?_⟩, fun i => ⟨hmem _, ?_⟩⟩
  · have h := hle i
    rw [setIntegral_lin_eq_cum hn i (ha i.castSucc_le_succ)] at h
    have e1 : (Fin.snoc (fun i => cum (d i.castSucc) (b i)) 1 : Fin (m + 1) → ℝ) i =
        cum (d i) (a i.succ) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Fin.succ_last, ha1, cum]; ring
      · rw [Fin.snoc_castSucc, hb, Fin.succ_castSucc]
    have e2 : (Fin.cons 0 (fun i => -cum (d i.succ) (b i)) : Fin (m + 1) → ℝ) i =
        -cum (d i) (a i.castSucc) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, Fin.castSucc_zero, ha0, cum]; ring
      · rw [Fin.cons_succ]
    rw [e1, e2]
    linarith
  · rw [cum, show c i.castSucc / 2 = 1 - d i.castSucc by linarith [hn i.castSucc]]
  · rw [cum, show c i.succ / 2 = 1 - d i.succ by linarith [hn i.succ]]; ring
  · have := cum_mem (h0 i.succ) (h2 i.succ) (hmem i.succ.castSucc)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · have h1 := hs (Fin.castSucc_lt_succ (i := i)).le
    have h3 := hmem i.succ.castSucc
    have e : cum (d i.castSucc) (b i) + -cum (d i.succ) (b i) =
        (d i.castSucc - d i.succ) * (b i * (1 - b i)) := by simp only [cum]; ring
    rw [e]
    exact mul_nonneg (sub_nonneg.2 h1) (mul_nonneg h3.1 (sub_nonneg.2 h3.2))
  · have h3 := hmem i.succ.castSucc
    exact ⟨sq_nonneg _, pow_le_one₀ h3.1 h3.2⟩

/-- **Theorem 4.** For normalized linear values with [descending intercepts](hyp:hs), ties allowed,
in [`[0, 2]`](hyp:h0,h2), [`u` is a feasible utility vector exactly when it satisfies the linear and
quadratic constraints with some `z`, `w`, `s`, and `t`](goal). -/
theorem mem_utilitySet_iff_conicRep (hn : ∀ i, c i / 2 + d i = 1) (hs : Antitone d)
    (h0 : ∀ i, 0 ≤ d i) (h2 : ∀ i, d i ≤ 2) :
    u ∈ utilitySet (interval 0 1) (lin c d) ↔ ∃ z w s t : Fin m → ℝ, IsConicRep c d u z w s t := by
  constructor
  · intro hu
    obtain ⟨z, w, s, t, h, -⟩ := exists_conicRep hn hs h0 h2 hu
    exact ⟨z, w, s, t, h⟩
  rintro ⟨z, w, s, t, h⟩
  have hcut (i : Fin m) : ∃ b ∈ Set.Icc (0 : ℝ) 1, cum (d i.succ) b = -w i := by
    have hc : ContinuousOn (cum (d i.succ)) (Set.Icc 0 1) := by unfold cum; fun_prop
    have := intermediate_value_Icc zero_le_one hc
    rw [show cum (d i.succ) 0 = 0 by rw [cum]; ring,
      show cum (d i.succ) 1 = 1 by rw [cum]; ring] at this
    obtain ⟨b, hb, e⟩ := this (show -w i ∈ Set.Icc (0 : ℝ) 1 from
      ⟨by linarith [(h.w_mem i).2], by linarith [(h.w_mem i).1]⟩)
    exact ⟨b, hb, e⟩
  choose b hb hbw using hcut
  have hz (i : Fin m) : z i ≤ cum (d i.castSucc) (b i) := by
    have e1 : z i = d i.castSucc * s i + (1 - d i.castSucc) * t i := by
      rw [h.z_eq, show c i.castSucc / 2 = 1 - d i.castSucc by linarith [hn i.castSucc]]
    have e2 : -w i = d i.succ * s i + (1 - d i.succ) * t i := by
      rw [h.w_eq, show c i.succ / 2 = 1 - d i.succ by linarith [hn i.succ]]; ring
    rw [e1]
    refine le_cum_of_epigraph (hs (Fin.castSucc_lt_succ (i := i)).le) (h0 _) (h2 _) (hb i)
      (h.epigraph i) ?_ ((hbw i).trans e2)
    rw [← e1, ← e2]
    linarith [h.sum_nonneg i]
  set a : Fin (m + 2) → ℝ := Fin.cons 0 (Fin.snoc b 1 : Fin (m + 1) → ℝ) with ha
  have ha' : a = Fin.snoc (Fin.cons 0 b : Fin (m + 1) → ℝ) 1 := by
    rw [ha]; exact Fin.cons_snoc_eq_snoc_cons 0 b 1
  have hsucc (i) : a (Fin.succ i) = (Fin.snoc b 1 : Fin (m + 1) → ℝ) i := by
    rw [ha, Fin.cons_succ]
  have hcast (i) : a (Fin.castSucc i) = (Fin.cons 0 b : Fin (m + 1) → ℝ) i := by
    rw [ha', Fin.snoc_castSucc]
  have hm1 (i) : a (Fin.succ i) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hsucc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact ⟨zero_le_one, le_rfl⟩
    · rw [Fin.snoc_castSucc]; exact hb j
  have hm2 (i) : a (Fin.castSucc i) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hcast]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rw [Fin.cons_succ]; exact hb j
  have hle (i) : u i ≤ cum (d i) (a i.succ) - cum (d i) (a i.castSucc) := by
    have e1 : (Fin.snoc z 1 : Fin (m + 1) → ℝ) i ≤ cum (d i) (a i.succ) := by
      rw [hsucc]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last, cum]; exact le_of_eq (by ring)
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hz j
    have e2 : (Fin.cons 0 w : Fin (m + 1) → ℝ) i = -cum (d i) (a i.castSucc) := by
      rw [hcast]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, Fin.cons_zero, cum]; ring
      · rw [Fin.cons_succ, Fin.cons_succ, hbw, neg_neg]
    linarith [h.le i]
  have hmono (i) : a (Fin.castSucc i) ≤ a (Fin.succ i) :=
    le_of_cum_le (h0 i) (h2 i) (hm2 i) (hm1 i) (by linarith [hle i, h.nonneg i])
  refine mem_utilitySet_of_cuts (Fin.monotone_iff_le_succ.2 hmono) (by rw [ha, Fin.cons_zero])
    (by rw [ha', Fin.snoc_last]) h.nonneg fun i => ?_
  rw [setIntegral_lin_eq_cum hn i (hmono i)]
  exact hle i

/-- **Theorem 4, last sentence, corrected.** For [strictly descending intercepts](hyp:hs), [the
constraints imply that every `s i` and `t i` is in `[0, 1]`](goal). -/
theorem IsConicRep.mem_Icc {z w s t : Fin m → ℝ} (h : IsConicRep c d u z w s t)
    (hn : ∀ i, c i / 2 + d i = 1) (hs : StrictAnti d) (i : Fin m) :
    s i ∈ Set.Icc (0 : ℝ) 1 ∧ t i ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := hs (Fin.castSucc_lt_succ (i := i))
  have h2 := h.epigraph i
  have e : z i + w i = (d i.castSucc - d i.succ) * (s i - t i) := by
    rw [h.z_eq, h.w_eq, show c i.castSucc / 2 = 1 - d i.castSucc by linarith [hn i.castSucc],
      show c i.succ / 2 = 1 - d i.succ by linarith [hn i.succ]]
    ring
  have h3 : 0 ≤ s i - t i := by
    have := h.sum_nonneg i
    rw [e] at this
    exact nonneg_of_mul_nonneg_right this (sub_pos.2 h1)
  have h4 : 0 ≤ s i := by nlinarith [sq_nonneg (s i)]
  have h5 : s i ≤ 1 := by nlinarith
  exact ⟨⟨h4, h5⟩, by nlinarith [sq_nonneg (s i)], by linarith⟩

/-- **The last sentence of Theorem 4 fails with ties.** [Two buyers with constant values 1 satisfy
every hypothesis, and the constraints hold with `u = 0` and `(s, t) = (0, 100)`](goal). -/
theorem conicRep_bounds_counterexample : ∃ (c d u : Fin 2 → ℝ) (z w s t : Fin 1 → ℝ),
    (∀ i, c i / 2 + d i = 1) ∧ Antitone d ∧ (∀ i, 0 ≤ d i ∧ d i ≤ 2) ∧
      IsConicRep c d u z w s t ∧ ¬ t 0 ≤ 1 := by
  refine ⟨0, 1, 0, 0, 0, 0, fun _ => 100, fun i => by simp, fun i j _ => le_rfl,
    fun i => ⟨zero_le_one, by norm_num⟩, ⟨fun i => le_rfl, fun i => ?_, fun i => by simp,
      fun i => by simp, fun i => by norm_num, fun i => by simp, fun i => by simp,
      fun i => by simp⟩, by norm_num⟩
  fin_cases i <;> simp [Fin.snoc]

/-! ### Theorem 5 and Algorithm 1 -/

/-- [The value of `[l, h]`](goal), `Λ_i = c_i/2 (h² - l²) + d_i (h - l)`. -/
noncomputable def lam {n : ℕ} (c d : Fin n → ℝ) (l h : ℝ) (i : Fin n) : ℝ :=
  c i / 2 * (h ^ 2 - l ^ 2) + d i * (h - l)

/-- [The normalized slope](goal) `(h - l)² c_i / Λ_i`. -/
noncomputable def cHat {n : ℕ} (c d : Fin n → ℝ) (l h : ℝ) (i : Fin n) : ℝ :=
  (h - l) ^ 2 * c i / lam c d l h i

/-- [The normalized intercept](goal) `(h - l) (c_i l + d_i) / Λ_i`. -/
noncomputable def dHat {n : ℕ} (c d : Fin n → ℝ) (l h : ℝ) (i : Fin n) : ℝ :=
  (h - l) * (c i * l + d i) / lam c d l h i

variable {l h : ℝ}

theorem cHat_add_dHat {n : ℕ} {c d : Fin n → ℝ} (hL : ∀ i, 0 < lam c d l h i) (i : Fin n) :
    cHat c d l h i / 2 + dHat c d l h i = 1 := by
  have := (hL i).ne'
  rw [cHat, dHat]
  field_simp
  rw [lam]
  ring

/-- [The normalized values have total one on `[0, 1]`](goal). -/
theorem setIntegral_hat {n : ℕ} {c d : Fin n → ℝ} (hL : ∀ i, 0 < lam c d l h i) (i : Fin n) :
    ∫ θ in Set.Icc 0 1, lin (cHat c d l h) (dHat c d l h) i θ = 1 := by
  rw [setIntegral_lin _ _ _ zero_le_one]
  linarith [cHat_add_dHat hL i]

theorem dHat_mem {n : ℕ} {c d : Fin n → ℝ} (hlh : l < h) (hL : ∀ i, 0 < lam c d l h i)
    (hv : ∀ i, ∀ θ ∈ Set.Icc l h, 0 ≤ lin c d i θ) (i : Fin n) :
    0 ≤ dHat c d l h i ∧ dHat c d l h i ≤ 2 := by
  have h1 := mul_nonneg (sub_pos.2 hlh).le (hv i l ⟨le_rfl, hlh.le⟩)
  have h2 := mul_nonneg (sub_pos.2 hlh).le (hv i h ⟨hlh.le, le_rfl⟩)
  simp only [lin] at h1 h2
  refine ⟨div_nonneg h1 (hL i).le, ?_⟩
  rw [dHat, div_le_iff₀ (hL i), lam]
  linarith

theorem lin_eq_hat {n : ℕ} {c d : Fin n → ℝ} (hlh : l < h) (hL : ∀ i, 0 < lam c d l h i)
    (i : Fin n) (θ : ℝ) : lin c d i θ =
      lam c d l h i / (h - l) * lin (cHat c d l h) (dHat c d l h) i ((θ - l) / (h - l)) := by
  have h1 := (hL i).ne'
  have h2 := (sub_pos.2 hlh).ne'
  simp only [lin, cHat, dHat]
  field_simp
  ring

theorem lin_comp {n k : ℕ} (c d : Fin n → ℝ) (σ : Fin k → Fin n) :
    (fun i => lin c d (σ i)) = lin (c ∘ σ) (d ∘ σ) := rfl

/-- Relabeling the buyers relabels the feasible utilities. -/
theorem mem_utilitySet_comp {ι κ Θ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Θ]
    {μ : Measure Θ} {v : ι → Θ → ℝ} (σ : κ ≃ ι) {u : ι → ℝ} :
    u ∈ utilitySet μ v ↔ (u ∘ σ) ∈ utilitySet μ (fun j => v (σ j)) := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨fun j => x (σ j), ⟨fun j => hx.aesm _, fun j => hx.nonneg _, ?_⟩, fun j => h _⟩
    filter_upwards [hx.sum_le] with θ hθ
    rwa [Equiv.sum_comp σ fun i => x i θ]
  · rintro ⟨x, hx, h⟩
    refine ⟨fun i => x (σ.symm i), ⟨fun j => hx.aesm _, fun j => hx.nonneg _, ?_⟩, fun i => ?_⟩
    · filter_upwards [hx.sum_le] with θ hθ
      rwa [Equiv.sum_comp σ.symm fun i => x i θ]
    · simpa using h (σ.symm i)

section Sorted

variable {σ : Equiv.Perm (Fin (m + 1))}

/-- After sorting by normalized intercept, the values on `[l, h]` meet the hypotheses of the cuts
theorem. -/
theorem sorted_lin (hlh : l < h) (hL : ∀ i, 0 < lam c d l h i)
    (hv : ∀ i, ∀ θ ∈ Set.Icc l h, 0 ≤ lin c d i θ) (hσ : Antitone (dHat c d l h ∘ σ)) :
    (∀ i, ∀ θ ∈ Set.Ioo l h, 0 < lin c d (σ i) θ) ∧
      IsRatioOrdered (fun i => lin c d (σ i)) l h := by
  have hl := sub_pos.2 hlh
  have hmem {θ} (hθ : θ ∈ Set.Ioo l h) : (θ - l) / (h - l) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hθ.1) hl, (div_lt_one hl).2 (by linarith [hθ.2])⟩
  constructor
  · intro i θ hθ
    rw [lin_eq_hat hlh hL]
    exact mul_pos (div_pos (hL _) hl) (lin_pos (cHat_add_dHat hL _) (dHat_mem hlh hL hv _).1
      (dHat_mem hlh hL hv _).2 (hmem hθ))
  · intro i j hij θ hθ θ' hθ' hle
    have := isRatioOrdered_lin (c := cHat c d l h ∘ σ) (d := dHat c d l h ∘ σ)
      (fun i => cHat_add_dHat hL (σ i)) hσ i j hij _ (hmem hθ) _ (hmem hθ')
      (div_le_div_of_nonneg_right (by linarith) hl.le)
    have h1 := mul_le_mul_of_nonneg_left this
      (mul_pos (div_pos (hL (σ i)) hl) (div_pos (hL (σ j)) hl)).le
    simp only [lin_eq_hat hlh hL (σ i), lin_eq_hat hlh hL (σ j)]
    simp only [← lin_comp] at h1
    linarith

/-- **Theorem 5.** On `[l, h]` with [positive total values](hyp:hL), let `σ` [sort the buyers by
descending normalized intercept](hyp:hσ). [`u` is feasible exactly when `u (σ j) = Λ (σ j) u' j` for
some `u'` feasible for the sorted normalized values on `[0, 1]`](goal). -/
theorem mem_utilitySet_iff_normalized (hlh : l < h) (hL : ∀ i, 0 < lam c d l h i)
    (hv : ∀ i, ∀ θ ∈ Set.Icc l h, 0 ≤ lin c d i θ) (hσ : Antitone (dHat c d l h ∘ σ)) :
    u ∈ utilitySet (interval l h) (lin c d) ↔
      ∃ u' ∈ utilitySet (interval 0 1) (lin (cHat c d l h ∘ σ) (dHat c d l h ∘ σ)),
        ∀ j, u (σ j) = lam c d l h (σ j) * u' j := by
  have hl := sub_pos.2 hlh
  obtain ⟨hpos, ho⟩ := sorted_lin hlh hL hv hσ
  have hn := fun i => cHat_add_dHat hL (σ i)
  have key (i) (a b : ℝ) (hab : a ≤ b) :
      ∫ θ in Set.Icc (l + (h - l) * a) (l + (h - l) * b), lin c d (σ i) θ =
        lam c d l h (σ i) *
          ∫ θ in Set.Icc a b, lin (cHat c d l h ∘ σ) (dHat c d l h ∘ σ) i θ := by
    have h1 := (hL (σ i)).ne'
    rw [setIntegral_lin _ _ _ (by nlinarith), setIntegral_lin _ _ _ hab]
    simp only [Function.comp, cHat, dHat]
    field_simp
    ring
  rw [mem_utilitySet_comp σ, mem_utilitySet_iff_cuts (v := fun i => lin c d (σ i)) hlh.le
    (fun _ => integrable_linear _ _ _ _) hpos ho]
  constructor
  · rintro ⟨hu0, a, ha, h0, h1, h2⟩
    refine ⟨fun j => u (σ j) / lam c d l h (σ j),
      (mem_utilitySet_iff_cuts zero_le_one (fun _ => integrable_linear _ _ _ _)
        (fun i _ hθ => lin_pos (hn i) (dHat_mem hlh hL hv _).1 (dHat_mem hlh hL hv _).2 hθ)
        (isRatioOrdered_lin hn hσ)).2 ⟨fun j => div_nonneg (hu0 j) (hL _).le,
          fun i => (a i - l) / (h - l), fun i j hij => ?_, by simp only [h0]; simp,
          by simp only [h1]; exact div_self hl.ne', fun i => ?_⟩, fun j => ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith [ha hij]) hl.le
    · have hk := key i _ _
        (div_le_div_of_nonneg_right (sub_le_sub_right (ha i.castSucc_le_succ) l) hl.le)
      rw [mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', add_sub_cancel, add_sub_cancel] at hk
      refine (div_le_iff₀ (hL _)).2 ?_
      rw [mul_comm]
      exact (h2 i).trans_eq hk
    · rw [mul_div_cancel₀ _ (hL _).ne']
  · rintro ⟨u', hu', he⟩
    obtain ⟨hu0, a, ha, h0, h1, h2⟩ := (mem_utilitySet_iff_cuts zero_le_one
      (fun _ => integrable_linear _ _ _ _) (fun i _ hθ => lin_pos (hn i)
        (dHat_mem hlh hL hv _).1 (dHat_mem hlh hL hv _).2 hθ) (isRatioOrdered_lin hn hσ)).1 hu'
    refine ⟨fun j => ?_, fun i => l + (h - l) * a i, fun i j hij => ?_, by simp only [h0]; ring,
      by simp only [h1]; ring, fun i => ?_⟩
    · rw [Function.comp, he]; exact mul_nonneg (hL _).le (hu0 j)
    · have := mul_le_mul_of_nonneg_left (ha hij) hl.le
      simp only
      linarith
    · rw [key i _ _ (ha i.castSucc_le_succ), Function.comp, he]
      exact mul_le_mul_of_nonneg_left (h2 i) (hL _).le

open Matrix in
/-- **Theorem 5, matrix form.** With `D = diag Λ` and the permutation matrix `P i j = 1{i = σ j}`,
[`U(v, [l, h]) = D P U(v̂_σ, [0, 1])`](goal). -/
theorem utilitySet_eq_image (hlh : l < h) (hL : ∀ i, 0 < lam c d l h i)
    (hv : ∀ i, ∀ θ ∈ Set.Icc l h, 0 ≤ lin c d i θ) (hσ : Antitone (dHat c d l h ∘ σ)) :
    utilitySet (interval l h) (lin c d) =
      (fun u' => (Matrix.diagonal (lam c d l h) *
        Matrix.of fun i j => if i = σ j then (1 : ℝ) else 0) *ᵥ u') ''
        utilitySet (interval 0 1) (lin (cHat c d l h ∘ σ) (dHat c d l h ∘ σ)) := by
  have e (u' : Fin (m + 1) → ℝ) (j) : ((Matrix.diagonal (lam c d l h) *
      Matrix.of fun i j => if i = σ j then (1 : ℝ) else 0) *ᵥ u') (σ j) =
        lam c d l h (σ j) * u' j := by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, σ.injective.eq_iff]
  ext u
  rw [mem_utilitySet_iff_normalized hlh hL hv hσ]
  constructor
  · rintro ⟨u', hu', he⟩
    refine ⟨u', hu', funext fun i => ?_⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [he]
    exact e u' j
  · rintro ⟨u', hu', rfl⟩
    exact ⟨u', hu', fun j => e u' j⟩

/-- **Algorithm 1 is correct.** For [feasible utilities `u`](hyp:hu) on `[l, h]` and buyers
[sorted by descending normalized intercept](hyp:hσ), [the greedy cuts exist, and whenever cuts
`a` start at `l`, end at `h`, and give each buyer but the last exactly `u`, the last buyer gets at
least `u` too](goal). -/
theorem greedy_partition (hlh : l < h) (hL : ∀ i, 0 < lam c d l h i)
    (hv : ∀ i, ∀ θ ∈ Set.Icc l h, 0 ≤ lin c d i θ) (hσ : Antitone (dHat c d l h ∘ σ))
    (hu : u ∈ utilitySet (interval l h) (lin c d)) :
    let IsGreedy : (Fin (m + 2) → ℝ) → Prop := fun a => Monotone a ∧ a 0 = l ∧
      a (Fin.last _) = h ∧ ∀ i : Fin m, ∫ θ in Set.Icc (a i.castSucc.castSucc) (a i.castSucc.succ),
        lin c d (σ i.castSucc) θ = u (σ i.castSucc)
    (∃ a, IsGreedy a) ∧ ∀ a, IsGreedy a → u (σ (Fin.last m)) ≤
      ∫ θ in Set.Icc (a (Fin.last m).castSucc) (a (Fin.last m).succ),
        lin c d (σ (Fin.last m)) θ := by
  intro IsGreedy
  obtain ⟨hpos, ho⟩ := sorted_lin hlh hL hv hσ
  obtain ⟨a, ha, h0, h1, h2, h3⟩ := exists_cuts hlh.le (v := fun i => lin c d (σ i))
    (fun _ => integrable_linear _ _ _ _) hpos ho ((mem_utilitySet_comp σ).1 hu)
  refine ⟨⟨a, ha, h0, h1, h2⟩, fun a' ⟨hb, hb0, hb1, hb2⟩ => ?_⟩
  -- a piece of given value has only one right endpoint
  have huniq (i) {q b b' : ℝ} (hq : l ≤ q) (hqb : q ≤ b) (hbb : b < b') (hb' : b' ≤ h) :
      ∫ θ in Set.Icc q b, lin c d (σ i) θ < ∫ θ in Set.Icc q b', lin c d (σ i) θ := by
    have := hpos i ((b + b') / 2) ⟨by linarith, by linarith⟩
    rw [setIntegral_lin _ _ _ hqb, setIntegral_lin _ _ _ (hqb.trans hbb.le)]
    simp only [lin] at this
    nlinarith [mul_pos (sub_pos.2 hbb) this]
  have hlow {a : Fin (m + 2) → ℝ} (ha : Monotone a) (h0 : a 0 = l) (i) : l ≤ a i :=
    h0 ▸ ha (Fin.zero_le i)
  have hhigh {a : Fin (m + 2) → ℝ} (ha : Monotone a) (h1 : a (Fin.last _) = h) (i) : a i ≤ h :=
    h1 ▸ ha (Fin.le_last i)
  have heq : ∀ i : Fin (m + 1), a' i.castSucc = a i.castSucc := by
    intro i
    induction i using Fin.induction with
    | zero => rw [Fin.castSucc_zero, h0, hb0]
    | succ i ih =>
      have e1 := h2 i
      have e2 := hb2 i
      rw [ih] at e2
      rw [← Fin.succ_castSucc]
      rcases lt_trichotomy (a' i.castSucc.succ) (a i.castSucc.succ) with hlt | heq | hlt
      · have := huniq i.castSucc (hlow ha h0 i.castSucc.castSucc)
          (ih ▸ hb i.castSucc.castSucc_le_succ) hlt (hhigh ha h1 _)
        rw [e2] at this
        exact absurd (this.trans_eq e1) (lt_irrefl _)
      · exact heq
      · have := huniq i.castSucc (hlow ha h0 i.castSucc.castSucc)
          (ha i.castSucc.castSucc_le_succ) hlt (hhigh hb hb1 _)
        rw [e2] at this
        exact absurd (e1.symm.trans_lt this) (lt_irrefl _)
  rw [heq, Fin.succ_last, hb1, ← h1, ← Fin.succ_last]
  exact h3

end Sorted

/-! ### Example 2: two buyers -/

/-- **Example 2.** [For two buyers, `u` is feasible exactly when `u ≥ 0` and some cut `a` in
`[0, 1]` gives `u₁ ≤ c₁/2 a² + d₁ a` and `u₂ ≤ c₂/2 (1 - a²) + d₂ (1 - a)`](goal). -/
theorem mem_utilitySet_two_iff {c d u : Fin 2 → ℝ} (hn : ∀ i, c i / 2 + d i = 1)
    (hs : Antitone d) (h0 : ∀ i, 0 ≤ d i) (h2 : ∀ i, d i ≤ 2) :
    u ∈ utilitySet (interval 0 1) (lin c d) ↔ (0 ≤ u 0 ∧ 0 ≤ u 1) ∧ ∃ a ∈ Set.Icc (0 : ℝ) 1,
      u 0 ≤ c 0 / 2 * a ^ 2 + d 0 * a ∧ u 1 ≤ c 1 / 2 * (1 - a ^ 2) + d 1 * (1 - a) := by
  rw [mem_utilitySet_iff_cuts (v := lin c d) zero_le_one (fun _ => integrable_linear _ _ _ _)
    (fun i _ hθ => lin_pos (hn i) (h0 i) (h2 i) hθ) (isRatioOrdered_lin hn hs),
    Fin.forall_fin_two]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, ha0, ha1, hle⟩
    have e1 : a 2 = 1 := ha1
    have h01 : a 0 ≤ a 1 := ha (by decide)
    have h12 : a 1 ≤ a 2 := ha (by decide)
    have g0 := hle 0
    have g1 := hle 1
    simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
      Fin.succ_one_eq_two] at g0 g1
    rw [setIntegral_lin _ _ _ h01, ha0] at g0
    rw [setIntegral_lin _ _ _ h12, e1] at g1
    exact ⟨a 1, ⟨ha0 ▸ h01, e1 ▸ h12⟩, by linarith, by linarith⟩
  · rintro ⟨a, ⟨ha0, ha1⟩, g0, g1⟩
    refine ⟨![0, a, 1], ?_, rfl, rfl, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [Fin.monotone_iff_le_succ]
      exact Fin.forall_fin_two.2 ⟨ha0, ha1⟩
    · change u 0 ≤ ∫ θ in Set.Icc 0 a, lin c d 0 θ
      rw [setIntegral_lin _ _ _ ha0]
      linarith
    · change u 1 ≤ ∫ θ in Set.Icc a 1, lin c d 1 θ
      rw [setIntegral_lin _ _ _ ha1]
      linarith

/-- The hull of a parabola arc, corrected: [`conv {(s, s²) : 0 ≤ s ≤ 1}` is
`{(s, t) : s² ≤ t ≤ s}`](goal). The paper prints `0 ≤ s, t ≤ 1` and `s² ≤ t`. -/
theorem convexHull_parabola :
    convexHull ℝ ((fun s : ℝ => (s, s ^ 2)) '' Set.Icc 0 1) = {q | q.1 ^ 2 ≤ q.2 ∧ q.2 ≤ q.1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩
      exact ⟨le_rfl, by simp only; nlinarith⟩
    · rintro ⟨s, t⟩ ⟨h1, h2⟩ ⟨s', t'⟩ ⟨h3, h4⟩ a b ha hb hab
      simp only at h1 h2 h3 h4
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      obtain rfl : a = 1 - b := by linarith
      constructor
      · nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s - s')),
          mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h3 hb]
      · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h4 hb]
  · rintro ⟨s, t⟩ ⟨h1, h2⟩
    simp only at h1 h2
    have hs0 : 0 ≤ s := (sq_nonneg s).trans (h1.trans h2)
    have hs1 : s ≤ 1 := by nlinarith
    have hc := convex_convexHull ℝ ((fun s : ℝ => (s, s ^ 2)) '' Set.Icc 0 1)
    have hp {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :=
      subset_convexHull ℝ ((fun s : ℝ => (s, s ^ 2)) '' Set.Icc 0 1) ⟨r, hr, rfl⟩
    have hd : (s, s) ∈ convexHull ℝ ((fun s : ℝ => (s, s ^ 2)) '' Set.Icc 0 1) := by
      have := hc (hp ⟨le_rfl, zero_le_one⟩) (hp ⟨zero_le_one, le_rfl⟩) (sub_nonneg.2 hs1) hs0
        (by ring)
      simpa using this
    rcases (h1.trans h2).eq_or_lt with he | hlt
    · rwa [show t = s by linarith]
    · have hpos : 0 < s - s ^ 2 := by linarith
      have := hc (hp ⟨hs0, hs1⟩) hd (a := (s - t) / (s - s ^ 2)) (b := (t - s ^ 2) / (s - s ^ 2))
        (div_nonneg (by linarith) hpos.le) (div_nonneg (by linarith) hpos.le)
        (by rw [← add_div, div_eq_one_iff_eq hpos.ne']; ring)
      convert this using 1
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hpos.ne'] <;> ring

/-- The hull as printed in Example 2 is too large: [`(0, 1)` is in the printed set but not in the
hull](goal). -/
theorem convexHull_parabola_printed_counterexample :
    ((0 : ℝ), (1 : ℝ)) ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ q.1 ^ 2 ≤ q.2} ∧
      ((0 : ℝ), (1 : ℝ)) ∉ convexHull ℝ ((fun s : ℝ => (s, s ^ 2)) '' Set.Icc 0 1) := by
  rw [convexHull_parabola]
  norm_num

end ExperimentLib.GaoKroer
