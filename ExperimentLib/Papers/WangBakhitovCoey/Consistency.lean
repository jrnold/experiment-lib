/-
Wang, Bakhitov & Coey (arXiv:2410.09267v2), Theorem 2 and Lemma 3: consistency and asymptotic
normality of the anchor estimator, in finite-sample form.

* `ConsistencyHyp`: the hypotheses of Theorems 1 and 2, with Theorem 2 (c)'s lower bound
  `W_l/|R_a| ≤ |w_ar|` replaced by the signed `W_l/|R_a| ≤ w_ar` on `V_a`. The printed `|w_ar|`
  allows `∑_r w_ar u_ar = 0` (`Thm1CE.muHat_undefined_counterexample` satisfies Theorem 2 (a)–(c)),
  and the proof of Lemma 3 uses the sign.
* `abs_muA_le` (**Lemma 3**): `|β̂_a 𝒲̂_a| ≤ M W_h |R_a|/(p²(1 − p)W_l)`.
* `muA_reads`: `β̂_a 𝒲̂_a` reads only `T_{R_a}`, `R_a = {r : E_ar(𝟏) = 1}`.
* `depCount_le`: summand `a` meets at most `d_𝒜 d_𝓡` summands.
* `var_muHat_le` (**Theorem 2 (i)**): `Var μ̂ ≤ (M W_h/(p²(1 − p)W_l))² d_𝒜³ d_𝓡/n_a`, the paper's
  `O(d_𝒜³ d_𝓡/n_a)` with its constant. `pr_abs_muHat_sub_ge_le`: `Pr[|μ̂ − μ| ≥ ε]` is at most that
  over `ε²`, so `μ̂` is consistent when `d_𝒜³ d_𝓡/n_a → 0`.
* `kolmogorov_dist_muHat_le` (**Theorem 2 (ii), finite form**): Rinott's bound,
  `|Pr[(μ̂ − μ)/√Var μ̂ ≤ s] − Φ(s)| ≤ rinottErr(d_𝒜 d_𝓡, n_a, 2K d_𝒜/(n_a √Var μ̂))`.
  `rinottErr_rate`: if `n_a Var μ̂ ≥ c`, this is at most `C(K, c) d_𝒜⁵ d_𝓡²/√n_a`, the paper's
  Wasserstein rate. `eventually_kolmogorov_dist_muHat_le`: along a sequence with
  `d_𝒜¹⁰ d_𝓡⁴/n_a → 0`, the Kolmogorov distance tends to zero, which gives the theorem's
  convergence in distribution. The paper's intermediate Wasserstein bound is not proved here.
* `Lemma3CE.bound_counterexample` (`Lemma3Counterexample.lean`): with the printed `|w_ar|` in
  (c), Lemma 3's bound fails at an instance where the estimator is defined.
-/
module

public import ExperimentLib.Papers.WangBakhitovCoey.Unbiased
public import ExperimentLib.Core.Design.SaturationDesign
public import ExperimentLib.Probability.RinottError

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace ExperimentLib
namespace WangBakhitovCoey

open Bipartite (ind ind_true ind_false)
open ExperimentLib.Probability (rinottErr)

variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]

/-- `R_a = {r : E_ar(𝟏) = 1}`. -/
def Rset (E : A → R → (R → Bool) → Bool) (a : A) : Finset R := univ.filter fun r => E a r one = true

/-- `A_r = {a : E_ar(𝟏) = 1}`. -/
def Aset (E : A → R → (R → Bool) → Bool) (r : R) : Finset A :=
  univ.filter fun a => E a r one = true

/-- **The hypotheses of Theorem 2** (with those of Theorem 1), [with the signed lower bound on
`w` over `V_a`](goal). -/
structure ConsistencyHyp (E : A → R → (R → Bool) → Bool) (G : A → R → Bool) (w u : A → R → ℝ)
    (α β : A → ℝ) (p Wl Wh M : ℝ) : Prop where
  rd : RDriven E
  anchor : AnchorAtOne E G
  hu : ∀ a r, u a r ≠ 0 → G a r = true
  p0 : 0 < p
  p1 : p < 1
  u0 : ∀ a r, 0 ≤ u a r
  V : ∀ a, ∃ r, u a r ≠ 0
  Wl0 : 0 < Wl
  /-- The signed lower bound `W_l ≤ |R_a| w_ar`, required only on `V_a = {r : u_ar ≠ 0}`. The
  paper's (c) asks for `W_l ≤ |R_a| |w_ar|` on all of `R_a`; this hypothesis is weaker in its range
  (`V_a ⊆ R_a`) and stronger in its sign, so it is not a strict strengthening of the printed (c). -/
  wl : ∀ a r, u a r ≠ 0 → Wl ≤ (Rset E a).card * w a r
  wh : ∀ a r, E a r one = true → (Rset E a).card * |w a r| ≤ Wh
  yM : ∀ a z, |yLin E w α β a z| ≤ M

/-- The summand `μ̂_a = β̂_a^u 𝒲̂_a(𝟏)^c`. -/
noncomputable def muA (D : FiniteDesign (R → Bool)) (p : ℝ) (E : A → R → (R → Bool) → Bool)
    (G : A → R → Bool) (w u : A → R → ℝ) (α β : A → ℝ) (a : A) (z : R → Bool) : ℝ :=
  betaHat D E w u (yLin E w α β) a z * WHat p E w (cAnchor G) a z

section Bounds

variable {E : A → R → (R → Bool) → Bool} {G : A → R → Bool} {w u : A → R → ℝ} {α β : A → ℝ}
  {p Wl Wh M : ℝ}

omit [Fintype A] [DecidableEq R] in
lemma ConsistencyHyp.mem_Rset (h : ConsistencyHyp E G w u α β p Wl Wh M) {a : A} {r : R}
    (hr : u a r ≠ 0) :
    r ∈ Rset E a := by
  simp [Rset, h.anchor a r (h.hu a r hr)]

omit [Fintype A] [DecidableEq R] in
lemma ConsistencyHyp.card_pos (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) :
    0 < (Rset E a).card := by
  obtain ⟨r, hr⟩ := h.V a
  exact Finset.card_pos.2 ⟨r, h.mem_Rset hr⟩

omit [Fintype A] [DecidableEq R] in
lemma ConsistencyHyp.sumU_pos (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) :
    0 < ∑ r, u a r := by
  obtain ⟨r₀, hr₀⟩ := h.V a
  exact Finset.sum_pos' (fun r _ => h.u0 a r)
    ⟨r₀, Finset.mem_univ _, lt_of_le_of_ne (h.u0 a r₀) (Ne.symm hr₀)⟩

omit [Fintype A] [DecidableEq R] in
/-- `|R_a| ∑_r w_ar u_ar ≥ W_l ∑_r u_ar`. -/
lemma ConsistencyHyp.sumWU_ge (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) :
    Wl * ∑ r, u a r ≤ (Rset E a).card * ∑ r, w a r * u a r := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hr : u a r = 0
  · simp [hr]
  · have := h.wl a r hr
    have := h.u0 a r
    nlinarith

lemma ConsistencyHyp.sumWU_pos (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) :
    0 < ∑ r, w a r * u a r := by
  have h1 := h.sumWU_ge a
  have h2 := mul_pos h.Wl0 (h.sumU_pos a)
  have h3 : (0 : ℝ) < (Rset E a).card := by exact_mod_cast h.card_pos a
  by_contra hle
  push Not at hle
  nlinarith

omit [Fintype A] in
lemma E_zU {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u : A → R → ℝ) (a : A) :
    (bern p h0 h1).E (zU u a) = ∑ r, u a r * p := by
  unfold zU
  rw [FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [FiniteDesign.E_const_mul, bern_E_ind]

/-- The [closed form of `β̂_a`](goal) under the hypotheses of Theorem 2. -/
lemma betaHat_eq (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) (z : R → Bool) :
    betaHat (bern p h.p0.le h.p1.le) E w u (yLin E w α β) a z
      = yLin E w α β a z * (∑ r, u a r * (ind (z r) - p))
        / (p * (1 - p) * ∑ r, w a r * u a r) := by
  unfold betaHat
  rw [E_zU, cov_x_zU_anchor h.rd h.anchor h.p0.le h.p1.le w u h.hu]
  unfold zU
  congr 2
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- `|β̂_a| ≤ M |R_a|/(p(1 − p) W_l)` (eq. (10)). -/
lemma abs_betaHat_le (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) (z : R → Bool) :
    |betaHat (bern p h.p0.le h.p1.le) E w u (yLin E w α β) a z|
      ≤ M * (Rset E a).card / (p * (1 - p) * Wl) := by
  rw [betaHat_eq h]
  have hp := h.p0; have hp1 := h.p1
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hU := h.sumWU_pos a
  have hS : |∑ r, u a r * (ind (z r) - p)| ≤ ∑ r, u a r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul, abs_of_nonneg (h.u0 a r)]
    have : |ind (z r) - p| ≤ 1 := by
      cases z r <;> simp [abs_le] <;> constructor <;> linarith
    nlinarith [h.u0 a r]
  have hM : 0 ≤ M := (abs_nonneg _).trans (h.yM a z)
  rw [abs_div, abs_mul, abs_of_pos (mul_pos hpq hU), div_le_div_iff₀ (mul_pos hpq hU)
    (mul_pos hpq h.Wl0)]
  have hge := h.sumWU_ge a
  have hy := h.yM a z
  have hc : (0 : ℝ) ≤ (Rset E a).card := Nat.cast_nonneg _
  calc |yLin E w α β a z| * |∑ r, u a r * (ind (z r) - p)| * (p * (1 - p) * Wl)
      ≤ M * (∑ r, u a r) * (p * (1 - p) * Wl) := by
        have := mul_le_mul hy hS (abs_nonneg _) hM
        exact mul_le_mul_of_nonneg_right this (mul_pos hpq h.Wl0).le
    _ = p * (1 - p) * M * (Wl * ∑ r, u a r) := by ring
    _ ≤ p * (1 - p) * M * ((Rset E a).card * ∑ r, w a r * u a r) := by gcongr
    _ = M * (Rset E a).card * (p * (1 - p) * ∑ r, w a r * u a r) := by ring

/-- `|𝒲̂_a(𝟏)^c| ≤ W_h/p` (eq. (9)). -/
lemma abs_WHat_le (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) (z : R → Bool) :
    |WHat p E w (cAnchor G) a z| ≤ Wh / p := by
  have hp := h.p0
  have hterm : ∀ r, |ind (z r) * w a r * (ind (E a r z) - cAnchor G a r) / p
      + w a r * cAnchor G a r| ≤ (if E a r one = true then |w a r| else 0) / p := by
    intro r
    have hrd := ind_mul_ind_rd h.rd a r z
    by_cases hE : E a r one = true
    · rw [if_pos hE]
      by_cases hG : G a r = true
      · have : ind (z r) * w a r * (ind (E a r z) - cAnchor G a r) / p + w a r * cAnchor G a r
            = w a r := by
          simp only [cAnchor, hG, ind_true]
          rw [hE] at hrd
          simp only [ind_true] at hrd
          field_simp
          linear_combination w a r * hrd
        rw [this, le_div_iff₀ hp]
        have : |w a r| * p ≤ |w a r| * 1 := mul_le_mul_of_nonneg_left h.p1.le (abs_nonneg _)
        linarith
      · have hc : cAnchor G a r = 0 := by simp [cAnchor, hG]
        rw [hc, mul_zero, add_zero, sub_zero, abs_div, abs_of_pos hp]
        refine div_le_div_of_nonneg_right ?_ hp.le
        rw [mul_right_comm, hrd, hE, ind_true, mul_one, abs_mul]
        have : |ind (z r)| ≤ 1 := by cases z r <;> simp
        nlinarith [abs_nonneg (w a r)]
    · have hG : G a r ≠ true := fun hG => hE (h.anchor a r hG)
      have hc : cAnchor G a r = 0 := by simp [cAnchor, hG]
      have hE' : E a r one = false := by simpa using hE
      rw [if_neg hE, hc, mul_zero, add_zero, sub_zero, mul_right_comm, hrd, hE', ind_false]
      simp
  unfold WHat
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => hterm r).trans ?_)
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have hc : (0 : ℝ) < (Rset E a).card := by exact_mod_cast h.card_pos a
  rw [← Finset.sum_filter]
  change ∑ r ∈ Rset E a, |w a r| ≤ Wh
  have : (Rset E a).card * ∑ r ∈ Rset E a, |w a r| ≤ (Rset E a).card * Wh := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ Rset E a, ((Rset E a).card : ℝ) * |w a r| ≤ ∑ _r ∈ Rset E a, Wh :=
          Finset.sum_le_sum fun r hr => h.wh a r (by simpa [Rset] using hr)
      _ = (Rset E a).card * Wh := by simp
  exact le_of_mul_le_mul_left this hc

/-- The constant `K = M W_h/(p²(1 − p) W_l)` of Lemma 3. -/
noncomputable def Kc (p Wl Wh M : ℝ) : ℝ := M * Wh / (p ^ 2 * (1 - p) * Wl)

/-- **Lemma 3.** [`|β̂_a 𝒲̂_a| ≤ M W_h |R_a|/(p²(1 − p)W_l)`](goal). -/
theorem abs_muA_le (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) (z : R → Bool) :
    |muA (bern p h.p0.le h.p1.le) p E G w u α β a z| ≤ Kc p Wl Wh M * (Rset E a).card := by
  unfold muA Kc
  have hp := h.p0; have hp1 := h.p1
  rw [abs_mul]
  have hM : 0 ≤ M := (abs_nonneg _).trans (h.yM a z)
  have hb := abs_betaHat_le h a z
  have hw := abs_WHat_le h a z
  have hbn : 0 ≤ M * (Rset E a).card / (p * (1 - p) * Wl) := by
    have : 0 < 1 - p := by linarith
    have := h.Wl0
    positivity
  calc _ ≤ M * (Rset E a).card / (p * (1 - p) * Wl) * (Wh / p) :=
        mul_le_mul hb hw (abs_nonneg _) hbn
    _ = M * Wh / (p ^ 2 * (1 - p) * Wl) * (Rset E a).card := by
        have : 0 < 1 - p := by linarith
        have := h.Wl0
        field_simp

lemma abs_muA_le_dA (h : ConsistencyHyp E G w u α β p Wl Wh M) (dA : ℕ)
    (hdA : ∀ a, (Rset E a).card ≤ dA) (a : A) (z : R → Bool) :
    |muA (bern p h.p0.le h.p1.le) p E G w u α β a z| ≤ Kc p Wl Wh M * dA := by
  refine (abs_muA_le h a z).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hdA a) ?_)
  have hM : 0 ≤ M := (abs_nonneg _).trans (h.yM a (fun _ => true))
  have hWh : 0 ≤ Wh := by
    obtain ⟨r, hr⟩ := h.V a
    have := h.wh a r (h.anchor a r (h.hu a r hr))
    have : (0 : ℝ) ≤ (Rset E a).card * |w a r| := by positivity
    linarith
  unfold Kc
  have : 0 < 1 - p := by linarith [h.p1]
  have := h.p0; have := h.Wl0
  positivity

/-- [`β̂_a 𝒲̂_a` reads only `T_{R_a}`](goal) (proof of Lemma 3). -/
theorem muA_reads (h : ConsistencyHyp E G w u α β p Wl Wh M) (a : A) :
    Statistics.DesignBased.ReadsOnly (α := fun _ : R => Bool) (Rset E a)
      (muA (bern p h.p0.le h.p1.le) p E G w u α β a) := by
  intro z z' hz
  have hx : xExp E w a z = xExp E w a z' := by
    rw [xExp_rd h.rd, xExp_rd h.rd]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : E a r one = true
    · rw [hz r (by simp [Rset, hr])]
    · simp [show E a r one = false by simpa using hr]
  have hzU : zU u a z = zU u a z' :=
    zU_reads u a z z' fun r hr => hz r (h.mem_Rset (mem_Vset.1 hr))
  have hW : WHat p E w (cAnchor G) a z = WHat p E w (cAnchor G) a z' := by
    unfold WHat
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : E a r one = true
    · have hzr := hz r (by simp [Rset, hr])
      rw [hzr, h.rd a r z z' hzr]
    · have hG : G a r ≠ true := fun hG => hr (h.anchor a r hG)
      have hc : cAnchor G a r = 0 := by simp [cAnchor, hG]
      have hE' : E a r one = false := by simpa using hr
      have k : ∀ y : R → Bool, ind (y r) * w a r * (ind (E a r y) - cAnchor G a r) / p
          + w a r * cAnchor G a r = 0 := by
        intro y
        have hrd := ind_mul_ind_rd h.rd a r y
        rw [hE', ind_false, mul_zero] at hrd
        rw [hc, mul_zero, add_zero, sub_zero, mul_right_comm, hrd, zero_mul, zero_div]
      rw [k z, k z']
  unfold muA betaHat yLin
  rw [hx, hzU, hW]

/-- [Summand `a` meets at most `d_𝒜 d_𝓡` summands](goal), itself included. -/
theorem depCount_le [DecidableEq A] (h : ConsistencyHyp E G w u α β p Wl Wh M) (dA dR : ℕ)
    (hdA : ∀ a, (Rset E a).card ≤ dA) (hdR : ∀ r, (Aset E r).card ≤ dR) (a : A) :
    Saturation.depCount (Rset E) a ≤ dA * dR := by
  unfold Saturation.depCount
  have hne : (Rset E a).Nonempty := Finset.card_pos.1 (h.card_pos a)
  have hsub : (univ.filter fun j => a = j ∨ ¬ Disjoint (Rset E a) (Rset E j))
      ⊆ (Rset E a).biUnion (Aset E) := by
    intro j hj
    have hj' : ¬ Disjoint (Rset E a) (Rset E j) := by
      rcases (Finset.mem_filter.1 hj).2 with rfl | hd
      · exact Finset.not_disjoint_iff_nonempty_inter.2 (by simpa using hne)
      · exact hd
    obtain ⟨r, hra, hrj⟩ := Finset.not_disjoint_iff.1 hj'
    exact Finset.mem_biUnion.2 ⟨r, hra, by simpa [Aset, Rset] using hrj⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ r ∈ Rset E a, (Aset E r).card ≤ ∑ _r ∈ Rset E a, dR := Finset.sum_le_sum fun r _ => hdR r
    _ = (Rset E a).card * dR := by simp
    _ ≤ dA * dR := Nat.mul_le_mul_right _ (hdA a)

end Bounds

/-! ### Theorem 2 (i) -/

variable [DecidableEq A] {E : A → R → (R → Bool) → Bool} {G : A → R → Bool} {w u : A → R → ℝ}
  {α β : A → ℝ} {p Wl Wh M : ℝ}

/-- **Theorem 2 (i), finite form.** Under [the hypotheses of Theorem 2](hyp:h), with [degrees
`|R_a| ≤ d_𝒜`](hyp:hdA) and [`|A_r| ≤ d_𝓡`](hyp:hdR),
[`Var μ̂ ≤ K² d_𝒜³ d_𝓡/n_a`](goal), `K = M W_h/(p²(1 − p)W_l)`. -/
theorem var_muHat_le (h : ConsistencyHyp E G w u α β p Wl Wh M) (dA dR : ℕ)
    (hdA : ∀ a, (Rset E a).card ≤ dA) (hdR : ∀ r, (Aset E r).card ≤ dR) :
    (bern p h.p0.le h.p1.le).Var
        (muHat (bern p h.p0.le h.p1.le) p E w u (cAnchor G) (yLin E w α β))
      ≤ Kc p Wl Wh M ^ 2 * ((dA : ℝ) ^ 3 * dR) / Fintype.card A := by
  set P := bern (R := R) p h.p0.le h.p1.le
  have hv := Saturation.var_sum_le_of_local (fun _ : R => coinDesign p h.p0.le h.p1.le)
    (Rset E) (muA P p E G w u α β) (muA_reads h) (Kc p Wl Wh M * dA)
    (abs_muA_le_dA h dA hdA) (dA * dR) (depCount_le h dA dR hdA hdR)
  change P.Var (fun z => ∑ a, muA P p E G w u α β a z) ≤ _ at hv
  have hmu : muHat P p E w u (cAnchor G) (yLin E w α β)
      = fun z => (1 / (Fintype.card A : ℝ)) * ∑ a, muA P p E G w u α β a z := rfl
  rw [hmu, FiniteDesign.Var_const_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card A) with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hn
    calc (1 / (Fintype.card A : ℝ)) ^ 2 * P.Var (fun z => ∑ a, muA P p E G w u α β a z)
        ≤ (1 / (Fintype.card A : ℝ)) ^ 2 *
            ((Fintype.card A : ℝ) * ((dA * dR : ℕ) : ℝ) * (Kc p Wl Wh M * dA) ^ 2) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by push_cast; field_simp

/-- **Theorem 2 (i), consistency.** Under [the hypotheses of Theorem 2](hyp:h) and
[`n_a > 0`](hyp:hn), for [every `ε > 0`](hyp:hε), [`Pr[|μ̂ − μ| ≥ ε] ≤ K² d_𝒜³ d_𝓡/(n_a ε²)`](goal),
so `μ̂ → μ` in probability when `d_𝒜³ d_𝓡/n_a → 0`. -/
theorem pr_abs_muHat_sub_ge_le (h : ConsistencyHyp E G w u α β p Wl Wh M) (dA dR : ℕ)
    (hdA : ∀ a, (Rset E a).card ≤ dA) (hdR : ∀ r, (Aset E r).card ≤ dR)
    (hn : 0 < Fintype.card A) {ε : ℝ} (hε : 0 < ε) :
    (bern p h.p0.le h.p1.le).Pr (fun z => ε ≤
        |muHat (bern p h.p0.le h.p1.le) p E w u (cAnchor G) (yLin E w α β) z
          - tte (yLin E w α β)|)
      ≤ Kc p Wl Wh M ^ 2 * ((dA : ℝ) ^ 3 * dR) / (Fintype.card A * ε ^ 2) := by
  set P := bern (R := R) p h.p0.le h.p1.le
  have hc := Saturation.localMean_chebyshev (fun _ : R => coinDesign p h.p0.le h.p1.le)
    (Rset E) (muA P p E G w u α β) (muA_reads h) (Kc p Wl Wh M * dA)
    (abs_muA_le_dA h dA hdA) (dA * dR) (depCount_le h dA dR hdA hdR) hn hε
  have hE : P.E (muHat P p E w u (cAnchor G) (yLin E w α β)) = tte (yLin E w α β) := by
    rw [E_muHat_eq h.rd h.anchor h.p0 h.p1 w u h.hu (fun a => (h.sumWU_pos a).ne') α β,
      tte_linear]
  rw [← hE]
  refine hc.trans_eq ?_
  push_cast
  ring

/-! ### Theorem 2 (ii) -/

/-- **Theorem 2 (ii), finite (Kolmogorov) form.** Under [the hypotheses of Theorem 2](hyp:h),
[degree bounds](hyp:hdA,hdR) and [`Var μ̂ > 0`](hyp:hV), [for every `s`,
`|Pr[(μ̂ − μ)/√Var μ̂ ≤ s] − Φ(s)| ≤ rinottErr(d_𝒜 d_𝓡, n_a, 2K d_𝒜/(n_a √Var μ̂))`](goal). -/
theorem kolmogorov_dist_muHat_le [Nonempty A] (h : ConsistencyHyp E G w u α β p Wl Wh M) (dA dR : ℕ)
    (hdA : ∀ a, (Rset E a).card ≤ dA) (hdR : ∀ r, (Aset E r).card ≤ dR)
    (hV : 0 < (bern p h.p0.le h.p1.le).Var
      (muHat (bern p h.p0.le h.p1.le) p E w u (cAnchor G) (yLin E w α β))) (s : ℝ) :
    |(bern p h.p0.le h.p1.le).Pr (fun z =>
        (muHat (bern p h.p0.le h.p1.le) p E w u (cAnchor G) (yLin E w α β) z
          - tte (yLin E w α β)) / Real.sqrt ((bern p h.p0.le h.p1.le).Var
            (muHat (bern p h.p0.le h.p1.le) p E w u (cAnchor G) (yLin E w α β))) ≤ s)
        - stdNormalCDF s|
      ≤ rinottErr ((dA * dR : ℕ) : ℝ) (Fintype.card A)
          (2 * (Kc p Wl Wh M * dA) / (Fintype.card A * Real.sqrt ((bern p h.p0.le h.p1.le).Var
            (muHat (bern p h.p0.le h.p1.le) p E w u (cAnchor G) (yLin E w α β))))) := by
  classical
  set P := bern (R := R) p h.p0.le h.p1.le with hPdef
  set Dc : R → FiniteDesign Bool := fun _ => coinDesign p h.p0.le h.p1.le
  have hD : P = prodDesign Dc := rfl
  set T := muHat P p E w u (cAnchor G) (yLin E w α β) with hTdef
  set μ := tte (yLin E w α β)
  set σ := Real.sqrt (P.Var T) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hV
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card A : ℝ) with hndef
  set X : A → (R → Bool) → ℝ := muA P p E G w u α β
  set b : ℝ := Kc p Wl Wh M * dA
  set X' : A → (R → Bool) → ℝ := fun a z => (X a z - P.E (X a)) / (n * σ) with hX'def
  have hX' : ∀ a, Statistics.DesignBased.ReadsOnly (α := fun _ : R => Bool) (Rset E a) (X' a) :=
    fun a z z' hz => by
      simp only [hX'def]
      rw [show X a z = X a z' from muA_reads h a z z' hz]
  set DG := Saturation.blockDepGraph Dc (Rset E) X' hX'
  have hdeg : ∀ a, (DG.nbhd a).card ≤ dA * dR := fun a => by
    refine le_trans (Finset.card_le_card fun j hj => ?_) (depCount_le h dA dR hdA hdR a)
    rw [Causalean.Mathlib.Probability.SteinMethod.DepGraph.mem_nbhd_iff] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hbound : ∀ a z, |X' a z| ≤ 2 * b / (n * σ) := by
    intro a z
    have hb1 := abs_muA_le_dA h dA hdA a z
    have hb2 : |P.E (X a)| ≤ b := P.abs_E_le (abs_muA_le_dA h dA hdA a)
    simp only [hX'def, abs_div, abs_of_pos (mul_pos hn hσ)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hn hσ).le
    exact (abs_sub _ _).trans (by linarith)
  have hmean : ∀ a, ∫ z, X' a z ∂(prodDesign Dc).toMeasure = 0 := by
    intro a
    rw [← hD, FiniteDesign.integral_toMeasure]
    simp only [hX'def, div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, zero_mul]
  have hET : P.E T = μ := by
    rw [hTdef, E_muHat_eq h.rd h.anchor h.p0 h.p1 w u h.hu (fun a => (h.sumWU_pos a).ne') α β]
    exact (tte_linear E w α β).symm
  have hTsum : ∀ z, T z = (1 / n) * ∑ a, X a z := fun z => rfl
  have hEX : P.E T = (1 / n) * ∑ a, P.E (X a) := by
    rw [show T = fun z => (1 / n) * ∑ a, X a z from rfl, P.E_const_mul, FiniteDesign.E_sum]
  have hsum : ∀ z, Causalean.Mathlib.Probability.SteinMethod.depSum X' z = (T z - μ) / σ := by
    intro z
    simp only [Causalean.Mathlib.Probability.SteinMethod.depSum, hX'def]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← hET, hEX, hTsum]
    field_simp
  have hvar : ∫ z, (Causalean.Mathlib.Probability.SteinMethod.depSum X' z) ^ 2
      ∂(prodDesign Dc).toMeasure = 1 := by
    rw [← hD, FiniteDesign.integral_toMeasure]
    simp only [hsum]
    rw [show (fun z => ((T z - μ) / σ) ^ 2) = fun z => (T z - μ) ^ 2 * (1 / σ ^ 2) from
        funext fun z => by ring, FiniteDesign.E_mul_const, hσdef, Real.sq_sqrt hV.le, ← hET]
    exact mul_one_div_cancel hV.ne'
  have hrin := Causalean.Mathlib.Probability.SteinMethod.DepGraph.abs_map_depSum_Iic_sub_le DG
    hdeg hbound hmean hvar s
  rw [← stdNormalCDF_eq_measureReal_Iic] at hrin
  have hconv : ((prodDesign Dc).toMeasure.map
      (Causalean.Mathlib.Probability.SteinMethod.depSum X')).real (Set.Iic s)
      = P.Pr (fun z => (T z - μ) / σ ≤ s) := by
    rw [Measure.real, Measure.map_apply (measurable_of_countable _) measurableSet_Iic, hD,
      FiniteDesign.Pr_eq_measureReal, Measure.real]
    congr 2
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hsum]
  rw [hconv] at hrin
  unfold rinottErr
  push_cast at hrin ⊢
  exact hrin

/-- **The rate.** If [`a, b ≥ 1`](hyp:ha,hb), [`n > 0`](hyp:hn), [`K ≥ 0`](hyp:hK) and
[`n v ≥ c > 0`](hyp:hc,hfloor), then [`rinottErr(ab, n, 2Ka/(n √v)) ≤ C(K, c) a⁵ b²/√n`](goal),
with `C(K, c) = (2π)^{-1/2} L + 16 L² + 10 L³` and `L = 2K/√c`. -/
theorem rinottErr_rate {a b n K c v : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 0 < n) (hK : 0 ≤ K)
    (hc : 0 < c) (hv : 0 < v) (hfloor : c ≤ n * v) :
    rinottErr (a * b) n (2 * K * a / (n * Real.sqrt v))
      ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * K / Real.sqrt c) + 16 * (2 * K / Real.sqrt c) ^ 2
          + 10 * (2 * K / Real.sqrt c) ^ 3) * (a ^ 5 * b ^ 2 / Real.sqrt n) := by
  set t := Real.sqrt n with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hn
  have htn : t ^ 2 = n := Real.sq_sqrt hn.le
  set L := 2 * K / Real.sqrt c with hL
  have hL0 : 0 ≤ L := by positivity
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  -- `B ≤ L a / t`
  set B := 2 * K * a / (n * Real.sqrt v) with hB
  have hB0 : 0 ≤ B := by positivity
  have hnv : Real.sqrt c ≤ t * Real.sqrt v := by
    rw [ht, ← Real.sqrt_mul hn.le]; exact Real.sqrt_le_sqrt hfloor
  have hBle : B ≤ L * a / t := by
    rw [hB, hL, div_le_div_iff₀ (by positivity) ht0]
    have : n * Real.sqrt v = t * (t * Real.sqrt v) := by rw [← mul_assoc, ← sq, htn]
    rw [this]
    have h2 : 2 * K * a * (t * Real.sqrt c) ≤ 2 * K * a * (t * (t * Real.sqrt v)) := by
      gcongr
    calc 2 * K * a * t = 2 * K * a * (t * Real.sqrt c) / Real.sqrt c := by field_simp
      _ ≤ 2 * K * a * (t * (t * Real.sqrt v)) / Real.sqrt c := by gcongr
      _ = 2 * K / Real.sqrt c * a * (t * (t * Real.sqrt v)) / 1 := by ring
      _ = _ := by ring
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have hk32 : (a * b) ^ ((3 : ℝ) / 2) ≤ (a * b) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hab (by norm_num)
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hk0 : 0 ≤ (a * b) ^ ((3 : ℝ) / 2) := by positivity
  unfold rinottErr
  rw [← htn]
  have hsqrt : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht0.le
  rw [hsqrt]
  have hBp : B ^ 2 ≤ (L * a / t) ^ 2 := pow_le_pow_left₀ hB0 hBle 2
  have hBc : B ^ 3 ≤ (L * a / t) ^ 3 := pow_le_pow_left₀ hB0 hBle 3
  have hc0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have ha5 : a ^ 2 * b ≤ a ^ 5 * b ^ 2 := by
    have : a ^ 2 ≤ a ^ 5 := pow_le_pow_right₀ ha (by norm_num)
    have : b ≤ b ^ 2 := by nlinarith
    calc a ^ 2 * b ≤ a ^ 5 * b := by gcongr
      _ ≤ a ^ 5 * b ^ 2 := by gcongr
  have ha4 : a ^ 4 * b ^ 2 ≤ a ^ 5 * b ^ 2 := by
    have : a ^ 4 ≤ a ^ 5 := pow_le_pow_right₀ ha (by norm_num)
    gcongr
  -- the three terms
  have T1 : (Real.sqrt (2 * Real.pi))⁻¹ * (a * b) * B
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * L * (a ^ 5 * b ^ 2 / t) := by
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (a * b) * B
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (a * b) * (L * a / t) := by gcongr
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * L * (a ^ 2 * b / t) := by ring
      _ ≤ _ := by gcongr
  have T2 : 16 * t * (a * b) ^ ((3 : ℝ) / 2) * B ^ 2 ≤ 16 * L ^ 2 * (a ^ 5 * b ^ 2 / t) := by
    calc 16 * t * (a * b) ^ ((3 : ℝ) / 2) * B ^ 2
        ≤ 16 * t * (a * b) ^ 2 * (L * a / t) ^ 2 := by gcongr
      _ = 16 * L ^ 2 * (a ^ 4 * b ^ 2 / t) := by field_simp
      _ ≤ _ := by gcongr
  have T3 : 10 * t ^ 2 * (a * b) ^ 2 * B ^ 3 ≤ 10 * L ^ 3 * (a ^ 5 * b ^ 2 / t) := by
    calc 10 * t ^ 2 * (a * b) ^ 2 * B ^ 3 ≤ 10 * t ^ 2 * (a * b) ^ 2 * (L * a / t) ^ 3 := by
          gcongr
      _ = 10 * L ^ 3 * (a ^ 5 * b ^ 2 / t) := by field_simp
  nlinarith [T1, T2, T3]

/-- A sequence of experiments for Theorem 2 (ii). -/
structure Exp where
  /-- The analysis units. -/
  A : Type
  /-- The randomization units. -/
  R : Type
  [fA : Fintype A]
  [dA : DecidableEq A]
  [fR : Fintype R]
  [dR : DecidableEq R]
  [neA : Nonempty A]
  /-- The realized edges: `E a r z` is whether edge `(a, r)` is present under assignment `z`. -/
  E : A → R → (R → Bool) → Bool
  /-- The anchor subgraph (Definition 3). -/
  G : A → R → Bool
  /-- The edge weights `w_ar` of the exposure `x_a`. -/
  w : A → R → ℝ
  /-- The estimator weights, supported on the anchor subgraph. -/
  u : A → R → ℝ
  /-- The intercepts `α_a` of the linear exposure-response outcome. -/
  α : A → ℝ
  /-- The slopes `β_a` of the linear exposure-response outcome. -/
  β : A → ℝ

attribute [instance] Exp.fA Exp.dA Exp.fR Exp.dR Exp.neA

/-- **Theorem 2 (ii).** Along [a sequence of experiments](hyp:X) satisfying [the hypotheses of
Theorem 2 with fixed `p, W_l, W_h, M`](hyp:h), [degree bounds `d_𝒜, d_𝓡 ≥ 1`](hyp:hdA,hdR,hd1),
[`n_a Var μ̂ ≥ c > 0`](hyp:hc,hfloor) and [`d_𝒜¹⁰ d_𝓡⁴/n_a → 0`](hyp:hrate),
[`sup_s |Pr[(μ̂ − μ)/√Var μ̂ ≤ s] − Φ(s)| → 0`](goal). -/
theorem eventually_kolmogorov_dist_muHat_le (X : ℕ → Exp) {p Wl Wh M c : ℝ}
    (h : ∀ t, ConsistencyHyp (X t).E (X t).G (X t).w (X t).u (X t).α (X t).β p Wl Wh M)
    (dA dR : ℕ → ℕ) (hdA : ∀ t a, (Rset (X t).E a).card ≤ dA t)
    (hdR : ∀ t r, (Aset (X t).E r).card ≤ dR t) (hd1 : ∀ t, 1 ≤ dA t ∧ 1 ≤ dR t) (hc : 0 < c)
    (hfloor : ∀ t, c ≤ Fintype.card (X t).A * (bern p (h t).p0.le (h t).p1.le).Var
      (muHat (bern p (h t).p0.le (h t).p1.le) p (X t).E (X t).w (X t).u (cAnchor (X t).G)
        (yLin (X t).E (X t).w (X t).α (X t).β)))
    (hrate : Tendsto (fun t => ((dA t : ℝ) ^ 10 * (dR t : ℝ) ^ 4) / Fintype.card (X t).A) atTop
      (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ s,
      |(bern p (h t).p0.le (h t).p1.le).Pr (fun z =>
        (muHat (bern p (h t).p0.le (h t).p1.le) p (X t).E (X t).w (X t).u (cAnchor (X t).G)
          (yLin (X t).E (X t).w (X t).α (X t).β) z - tte (yLin (X t).E (X t).w (X t).α (X t).β))
          / Real.sqrt ((bern p (h t).p0.le (h t).p1.le).Var
            (muHat (bern p (h t).p0.le (h t).p1.le) p (X t).E (X t).w (X t).u (cAnchor (X t).G)
              (yLin (X t).E (X t).w (X t).α (X t).β))) ≤ s) - stdNormalCDF s| ≤ ε := by
  intro ε hε
  have hK : 0 ≤ Kc p Wl Wh M := by
    have h0 := h 0
    have hM : 0 ≤ M := (abs_nonneg _).trans (h0.yM (Classical.arbitrary _) (fun _ => true))
    obtain ⟨r, hr⟩ := h0.V (Classical.arbitrary _)
    have hw := h0.wh _ r (h0.anchor _ r (h0.hu _ r hr))
    have hWh : 0 ≤ Wh := le_trans (by positivity) hw
    have := h0.p0; have := h0.Wl0; have : 0 < 1 - p := by linarith [h0.p1]
    unfold Kc; positivity
  set C := (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Kc p Wl Wh M / Real.sqrt c)
    + 16 * (2 * Kc p Wl Wh M / Real.sqrt c) ^ 2 + 10 * (2 * Kc p Wl Wh M / Real.sqrt c) ^ 3
  have hlim : Tendsto (fun t => C * Real.sqrt (((dA t : ℝ) ^ 10 * (dR t : ℝ) ^ 4)
      / Fintype.card (X t).A)) atTop (𝓝 0) := by
    simpa using (hrate.sqrt).const_mul C
  filter_upwards [hlim.eventually (ge_mem_nhds hε)] with t ht s
  have hn : (0 : ℝ) < Fintype.card (X t).A := by exact_mod_cast Fintype.card_pos
  have hV : 0 < (bern p (h t).p0.le (h t).p1.le).Var
      (muHat (bern p (h t).p0.le (h t).p1.le) p (X t).E (X t).w (X t).u (cAnchor (X t).G)
        (yLin (X t).E (X t).w (X t).α (X t).β)) := by
    have := hfloor t
    by_contra hle
    push Not at hle
    nlinarith
  refine (kolmogorov_dist_muHat_le (h t) (dA t) (dR t) (hdA t) (hdR t) hV s).trans ?_
  have hrr := rinottErr_rate (a := (dA t : ℝ)) (b := (dR t : ℝ)) (by exact_mod_cast (hd1 t).1)
    (by exact_mod_cast (hd1 t).2) hn hK hc hV (hfloor t)
  push_cast
  refine (le_of_eq_of_le (by ring_nf) hrr).trans (le_trans (le_of_eq ?_) ht)
  rw [Real.sqrt_div' _ hn.le]
  congr 1
  rw [show ((dA t : ℝ) ^ 10 * (dR t : ℝ) ^ 4) = ((dA t : ℝ) ^ 5 * (dR t : ℝ) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

end WangBakhitovCoey
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangBakhitovCoey

@[deprecated (since := "2026-12-13")] alias Thm2Hyp := ConsistencyHyp
@[deprecated (since := "2026-12-13")] alias theorem2_var := var_muHat_le
@[deprecated (since := "2026-12-13")] alias theorem2_chebyshev := pr_abs_muHat_sub_ge_le
@[deprecated (since := "2026-12-13")] alias theorem2_kolmogorov := kolmogorov_dist_muHat_le
@[deprecated (since := "2026-12-13")] alias theorem2_clt := eventually_kolmogorov_dist_muHat_le

end ExperimentLib.WangBakhitovCoey
