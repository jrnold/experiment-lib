/-
Jia, Kallus & Yu (arXiv:2312.15574v6): eq. (p_min), and the variance and MSE bounds with the
constants the paper prints, for a finite environment.

* `Setup.pmin`: the paper's `p_i^min`, the minimum of `p^r_{ita}` over rounds and arms.
  `pmin_ge` (`≥ 2^{−d(1 + ⌈r/ℓ⌉)}` always) and `pmin_eq` (equality when `T ≥ r + ℓ`).
* `var_le_printed`: `Var(Δ̂^r) ≤ 8(1 + σ²) ((r + ℓ)/T) N^{−2} ∑_{i≁i'} (p_i p_{i'})^{−1/2}` for
  `r ≥ t_mix` and the fair design. The paper's proof counts `r + ℓ` rounds near `t` instead of
  `2(r + ℓ) + 1` and uses a false decay rate for the far ones (`Counterexamples.lean`), but the
  printed constant absorbs both. If `T > r + ℓ + 1`, a window meets two blocks, so `p_i ≤ 1/4`,
  and the spare part of the near term pays for the far one. If `T ≤ r + ℓ + 1`, no two rounds
  are far apart.
* `mse_le_printed`: the same for the MSE. `General.lean` lifts both to arbitrary state spaces.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Variance
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace JiaKallusYu

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

namespace Setup

variable (S : Setup U K)

/-- The paper's [minimum exposure probability `p_i^min = min_{t,a} p^r_{ita}`](goal). -/
noncomputable def pmin (r : ℕ) (i : U) : ℝ := ⨅ x : Fin S.T × Bool, S.expProb r x.2 i x.1

lemma pmin_le (r : ℕ) (i : U) (a : Bool) (t : Fin S.T) : S.pmin r i ≤ S.expProb r a i t :=
  ciInf_le (Set.finite_range fun x : Fin S.T × Bool => S.expProb r x.2 i x.1).bddBelow (t, a)

lemma pmin_pos (hT : 0 < S.T) (r : ℕ) (i : U) : 0 < S.pmin r i := by
  have : Nonempty (Fin S.T × Bool) := ⟨(⟨0, hT⟩, true)⟩
  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite (f := fun x : Fin S.T × Bool => S.expProb r x.2 i x.1)
  unfold pmin
  rw [← hx]
  exact S.expProb_pos _ _ _ _

lemma prob_half (hq : S.q = 1 / 2) (a : Bool) : S.prob a = 1 / 2 := by
  unfold prob; cases a <;> norm_num [hq]

/-- **Eq. (p_min), as an inequality.** For [the fair design](hyp:hq) and [a nonempty
horizon](hyp:hT), [`p_i^min ≥ 2^{−d_Π(i)(1 + ⌈r/ℓ⌉)}`](goal). -/
theorem pmin_ge (hq : S.q = 1 / 2) (hT : 0 < S.T) (r : ℕ) (i : U) :
    (1 / 2 : ℝ) ^ (S.cdeg i * ((r + S.ℓ - 1) / S.ℓ + 1)) ≤ S.pmin r i := by
  have : Nonempty (Fin S.T × Bool) := ⟨(⟨0, hT⟩, true)⟩
  refine le_ciInf fun x => ?_
  have := S.expProb_ge r x.2 i x.1
  rwa [S.prob_half hq] at this

omit [Fintype U] [DecidableEq U] [Fintype K] in
lemma cells_eq (r : ℕ) (i : U) (t : Fin S.T) :
    S.cells r i t = ((S.nb i).image S.clus) ×ˢ ((S.window r t).image S.blk) := by
  ext c
  simp only [cells, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨j, s, ⟨hj, hs⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, ⟨s, hs, rfl⟩⟩
  · rintro ⟨⟨j, hj, h1⟩, ⟨s, hs, h2⟩⟩; exact ⟨j, s, ⟨hj, hs⟩, Prod.ext h1 h2⟩

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
/-- With [a horizon of at least `r + ℓ` rounds](hyp:hT), [the window at the 0-indexed round
`r + ℓ − 1` meets `1 + ⌈r/ℓ⌉` blocks](goal). -/
lemma numBlocks_eq (r : ℕ) (hT : r + S.ℓ ≤ S.T) :
    ((S.window r ⟨r + S.ℓ - 1, by have := S.hℓ; omega⟩).image S.blk).card
      = (r + S.ℓ - 1) / S.ℓ + 1 := by
  have hℓ := S.hℓ
  refine le_antisymm (S.numBlocks_le r _) ?_
  set c := (r + S.ℓ - 1) / S.ℓ
  have hc : c * S.ℓ ≤ r + S.ℓ - 1 := Nat.div_mul_le_self _ _
  have hb : ∀ b, b ≤ c → b * S.ℓ ≤ r + S.ℓ - 1 := fun b hb =>
    (Nat.mul_le_mul_right _ hb).trans hc
  have hlt : ∀ b, b ≤ c → b < S.T := fun b hb' => by
    have := hb b hb'; have := Nat.le_mul_of_pos_right b hℓ; omega
  have : ((Finset.range (c + 1)).attach.image fun b =>
      (⟨b.1, hlt b.1 (by have := Finset.mem_range.mp b.2; omega)⟩ : Fin S.T))
      ⊆ (S.window r ⟨r + S.ℓ - 1, by omega⟩).image S.blk := by
    intro x hx
    obtain ⟨⟨b, hbm⟩, -, rfl⟩ := Finset.mem_image.mp hx
    have hbc : b ≤ c := by have := Finset.mem_range.mp hbm; omega
    have h1 := hb b hbc
    refine Finset.mem_image.mpr ?_
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · refine ⟨⟨S.ℓ - 1, by omega⟩, S.mem_window.mpr ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
      exact Fin.ext (Nat.div_eq_of_lt (Nat.sub_lt hℓ one_pos))
    · have h2 : S.ℓ ≤ b * S.ℓ := Nat.le_mul_of_pos_left _ hpos
      refine ⟨⟨b * S.ℓ, by omega⟩, S.mem_window.mpr ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
      exact Fin.ext (Nat.mul_div_cancel _ hℓ)
  refine le_trans (le_of_eq ?_) (Finset.card_le_card this)
  rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (Fin.mk.inj h)),
    Finset.card_attach, Finset.card_range]

/-- **Eq. (p_min).** For [the fair design](hyp:hq) and [a horizon of at least `r + ℓ`
rounds](hyp:hT), [`p_i^min = 2^{−d_Π(i)(1 + ⌈r/ℓ⌉)}`](goal). -/
theorem pmin_eq (hq : S.q = 1 / 2) (r : ℕ) (hT : r + S.ℓ ≤ S.T) (i : U) :
    S.pmin r i = (1 / 2 : ℝ) ^ (S.cdeg i * ((r + S.ℓ - 1) / S.ℓ + 1)) := by
  have hℓ := S.hℓ
  refine le_antisymm ?_ (S.pmin_ge hq (by omega) r i)
  refine (S.pmin_le r i true ⟨r + S.ℓ - 1, by omega⟩).trans (le_of_eq ?_)
  rw [S.expProb_eq, S.prob_half hq, S.cells_eq, Finset.card_product, S.numBlocks_eq r hT]
  rfl

/-- If [the horizon exceeds one block](hyp:hT) and [`r ≥ 1`](hyp:hr), then [`p_i^min ≤ 1/4` for
the fair design](goal): the window at the first round of the second block meets two blocks. -/
lemma pmin_le_quarter (hq : S.q = 1 / 2) {r : ℕ} (hr : 1 ≤ r) (hT : S.ℓ < S.T) (i : U) :
    S.pmin r i ≤ 1 / 4 := by
  have hℓ := S.hℓ
  refine (S.pmin_le r i true ⟨S.ℓ, hT⟩).trans ?_
  rw [S.expProb_eq, S.prob_half hq]
  have h2 : 2 ≤ (S.cells r i ⟨S.ℓ, hT⟩).card := by
    have hne : (S.clus i, S.blk ⟨S.ℓ - 1, by omega⟩) ≠ (S.clus i, S.blk ⟨S.ℓ, hT⟩) := by
      intro h
      have h' := congrArg (fun x => x.2.val) h
      simp only [blk, Nat.div_self hℓ, Nat.div_eq_of_lt (show S.ℓ - 1 < S.ℓ by omega)] at h'
      omega
    rw [← Finset.card_pair hne]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image.mpr ⟨(i, ⟨S.ℓ - 1, by omega⟩), Finset.mem_product.mpr
        ⟨S.self_mem i, S.mem_window.mpr ⟨by simp only; omega, by simp only; omega⟩⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(i, ⟨S.ℓ, hT⟩), Finset.mem_product.mpr
        ⟨S.self_mem i, S.mem_window.mpr ⟨by simp only; omega, le_rfl⟩⟩, rfl⟩
  calc (1 / 2 : ℝ) ^ (S.cells r i ⟨S.ℓ, hT⟩).card ≤ (1 / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    _ = 1 / 4 := by norm_num

lemma vt_le_two_div (r : ℕ) (i : U) (t : Fin S.T) {p : ℝ} (hp : 0 < p)
    (h : ∀ a, p ≤ S.expProb r a i t) : S.vt r i t ≤ 2 / p := by
  unfold vt
  have h1 := one_div_le_one_div_of_le hp (h true)
  have h0 := one_div_le_one_div_of_le hp (h false)
  have : 2 / p = 1 / p + 1 / p := by ring
  linarith

/-- The paper's [dependence sum `∑_{i ≁ i'} (p_i^min p_{i'}^min)^{−1/2}`](goal). -/
noncomputable def depSum (r : ℕ) : ℝ :=
  ∑ i, ∑ i', (if S.Dep i i' then 1 / Real.sqrt (S.pmin r i * S.pmin r i') else 0)

lemma depSum_nonneg (r : ℕ) : 0 ≤ S.depSum r :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => by split_ifs <;> positivity

lemma sqrt_two_div_mul {p p' : ℝ} (hp : 0 < p) (hp' : 0 < p') :
    Real.sqrt (2 / p * (2 / p')) = 2 * (1 / Real.sqrt (p * p')) := by
  rw [show 2 / p * (2 / p') = 2 ^ 2 * (1 / (p * p')) by field_simp,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_div zero_le_one,
    Real.sqrt_one]

end Setup

/-- For [`0 < t_mix ≤ r`](hyp:htm,hr) and `ρ = e^{−1/t_mix}`, [the geometric tail
`ρ^{r+1}/(1 − ρ)` is at most `r/2`](goal). -/
lemma geom_tail_le {tmix : ℝ} (htm : 0 < tmix) {r : ℕ} (hr : tmix ≤ r) :
    Real.exp (-1 / tmix) ^ (r + 1) / (1 - Real.exp (-1 / tmix)) ≤ r / 2 := by
  set ρ := Real.exp (-1 / tmix)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htm)
  have h1 : ρ ^ r ≤ 1 / 2 := by
    have : ρ ^ r = Real.exp (-(r / tmix)) := by
      simp only [ρ]; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [this]
    have h1r : 1 ≤ (r : ℝ) / tmix := (one_le_div htm).mpr hr
    calc Real.exp (-(r / tmix)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith [Real.exp_neg_one_lt_d9]
  have h2 : ρ ≤ tmix * (1 - ρ) := by
    have h := Real.add_one_le_exp (1 / tmix)
    have he : ρ * Real.exp (1 / tmix) = 1 := by
      simp only [ρ]; rw [← Real.exp_add]; simp [neg_div]
    have h3 : ρ * (1 / tmix + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h hρ0.le).trans he.le
    have h4 : ρ * (1 / tmix + 1) * tmix ≤ 1 * tmix := mul_le_mul_of_nonneg_right h3 htm.le
    have h5 : ρ * (1 / tmix + 1) * tmix = ρ + ρ * tmix := by field_simp
    linarith
  rw [div_le_iff₀ (by linarith), pow_succ]
  have h6 : tmix * (1 - ρ) ≤ r * (1 - ρ) := mul_le_mul_of_nonneg_right hr (by linarith)
  nlinarith

namespace Model

variable {S : Setup U K} {Ω : Type*} [Fintype Ω] (M : Model S Ω)

/-- **Proposition 3 with the printed constant**, for a finite environment. For [the fair
design](hyp:hq) and [`r ≥ t_mix > 0`](hyp:htm,hr), under [means in `[0, 1]`](hyp:hB), [causal
means](hyp:hC), [decaying temporal interference](hyp:hmix), [decaying conditional
covariances](hyp:hcc) and [conditional second moments at most `1 + σ²`](hyp:hσ,hM2),
[`Var(Δ̂^r) ≤ 8(1 + σ²) ((r + ℓ)/T) N^{−2} ∑_{i≁i'} (p_i p_{i'})^{−1/2}`](goal). -/
theorem var_le_printed {tmix σ2 : ℝ} (htm : 0 < tmix) (r : ℕ) (hr : tmix ≤ r)
    (hq : S.q = 1 / 2) (hσ : 0 ≤ σ2) (hB : M.MeanBounded) (hC : M.Causal)
    (hmix : M.Mixing (Real.exp (-1 / tmix))) (hcc : M.CondCov (Real.exp (-1 / tmix)))
    (hM2 : M.SecondMoment (1 + σ2)) :
    M.joint.Var (M.est r) ≤ 8 * (1 + σ2) * ((r + S.ℓ : ℝ) / S.T)
      * ((1 / (Fintype.card U : ℝ) ^ 2) * S.depSum r) := by
  set ρ := Real.exp (-1 / tmix)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htm)
  have hr1 : 1 ≤ r := by
    have : (0 : ℝ) < r := htm.trans_le hr
    exact_mod_cast this
  have hℓ1 : (1 : ℝ) ≤ S.ℓ := by exact_mod_cast S.hℓ
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hM0 : (0 : ℝ) ≤ 1 + σ2 := by linarith
  have hL := S.depSum_nonneg r
  rcases Nat.eq_zero_or_pos S.T with hT0 | hT
  · refine (M.var_le_pairs hρ0.le hρ1.le hB hC hmix hcc hM2 hM0 r).trans (le_of_eq ?_)
    simp [hT0]
  have hTr : (0 : ℝ) < S.T := by exact_mod_cast hT
  have hp := S.pmin_pos hT r
  have hvt : ∀ i t, S.vt r i t ≤ 2 / S.pmin r i := fun i t =>
    S.vt_le_two_div r i t (hp i) fun a => S.pmin_le r i a t
  have hN2 : (0 : ℝ) ≤ 1 / (Fintype.card U : ℝ) ^ 2 := by positivity
  by_cases hlong : r + S.ℓ + 1 < S.T
  · -- long horizon: a window meets two blocks, so `p_i ≤ 1/4`
    refine (M.var_le hρ0.le hρ1 hB hC hmix hcc hM2 hM0 r (fun i => 2 / S.pmin r i) hvt).trans ?_
    have hs1 : ∑ i, ∑ i', (if S.Dep i i' then Real.sqrt (2 / S.pmin r i * (2 / S.pmin r i')) else 0)
        = 2 * S.depSum r := by
      unfold Setup.depSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Setup.sqrt_two_div_mul (hp i) (hp i')]
      split_ifs <;> simp
    have hs2 : ∑ i, ∑ i', (if S.Dep i i' then (1 : ℝ) else 0) ≤ S.depSum r / 4 := by
      unfold Setup.depSum
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i' _ => ?_
      split_ifs
      · have h1 := S.pmin_le_quarter hq hr1 (by omega) i
        have h2 := S.pmin_le_quarter hq hr1 (by omega) i'
        have h3 : Real.sqrt (S.pmin r i * S.pmin r i') ≤ 1 / 4 := by
          rw [show (1 / 4 : ℝ) = Real.sqrt ((1 / 4) * (1 / 4)) by
            rw [Real.sqrt_mul_self (by norm_num)]]
          exact Real.sqrt_le_sqrt (mul_le_mul h1 h2 (hp i').le (by norm_num))
        have h4 : 0 < Real.sqrt (S.pmin r i * S.pmin r i') :=
          Real.sqrt_pos.mpr (mul_pos (hp i) (hp i'))
        have := one_div_le_one_div_of_le h4 h3
        norm_num at this ⊢
        linarith
      · simp
    have htail := geom_tail_le htm hr
    rw [hs1]
    set L := S.depSum r
    set n2 := 1 / (Fintype.card U : ℝ) ^ 2
    set τ := ρ ^ (r + 1) / (1 - ρ)
    have hτ0 : 0 ≤ τ := div_nonneg (by positivity) (by linarith)
    have hfar : 24 * τ / S.T * (n2 * ∑ i, ∑ i', (if S.Dep i i' then (1 : ℝ) else 0))
        ≤ 12 * r / S.T * (n2 * (L / 4)) := by
      refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) hTr.le)
        (mul_le_mul_of_nonneg_left hs2 hN2) (mul_nonneg hN2 ?_) (by positivity)
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => by split_ifs <;> norm_num
    refine (add_le_add_right hfar _).trans ?_
    have hnL : 0 ≤ n2 * L / S.T := div_nonneg (mul_nonneg hN2 hL) hTr.le
    have key : (4 * (r + S.ℓ : ℝ) + 2) * (1 + σ2) + 3 * r ≤ 8 * (1 + σ2) * (r + S.ℓ) := by
      nlinarith
    calc _ = ((4 * (r + S.ℓ : ℝ) + 2) * (1 + σ2) + 3 * r) * (n2 * L / S.T) := by ring
      _ ≤ (8 * (1 + σ2) * (r + S.ℓ)) * (n2 * L / S.T) := mul_le_mul_of_nonneg_right key hnL
      _ = _ := by ring
  · -- short horizon: no two rounds are more than `r + ℓ` apart
    push Not at hlong
    refine (M.var_le_pairs hρ0.le hρ1.le hB hC hmix hcc hM2 hM0 r).trans ?_
    have hbeta : ∀ i t i' t', S.beta r (1 + σ2) ρ i t i' t'
        ≤ 2 * (1 + σ2) * (if S.Dep i i' then 1 / Real.sqrt (S.pmin r i * S.pmin r i') else 0) := by
      intro i t i' t'
      unfold Setup.beta
      split_ifs with hd hg
      · have := Real.sqrt_le_sqrt (mul_le_mul (hvt i t) (hvt i' t') (S.vt_pos r i' t').le
          (div_pos two_pos (hp i)).le)
        rw [Setup.sqrt_two_div_mul (hp i) (hp i')] at this
        nlinarith
      · exfalso; unfold gap at hg; omega
      · simp
    have hsum : ∑ a : U × Fin S.T, ∑ b : U × Fin S.T, S.beta r (1 + σ2) ρ a.1 a.2 b.1 b.2
        ≤ (S.T : ℝ) ^ 2 * (2 * (1 + σ2) * S.depSum r) := by
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        hbeta a.1 a.2 b.1 b.2).trans (le_of_eq ?_)
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Setup.depSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      ring
    refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
    have hT2 : (S.T : ℝ) ≤ r + S.ℓ + 1 := by exact_mod_cast hlong
    have hT0 := hTr.ne'
    have e1 : (1 / ((Fintype.card U : ℝ) * S.T)) ^ 2 * ((S.T : ℝ) ^ 2 * (2 * (1 + σ2) * S.depSum r))
        = (2 * S.T) * ((1 + σ2) * (1 / (Fintype.card U : ℝ) ^ 2 * S.depSum r) / S.T) := by
      rcases eq_or_ne (Fintype.card U : ℝ) 0 with h | h
      · simp [h]
      · field_simp
    have e2 : 8 * (1 + σ2) * ((r + S.ℓ : ℝ) / S.T) * (1 / (Fintype.card U : ℝ) ^ 2 * S.depSum r)
        = (8 * (r + S.ℓ : ℝ)) * ((1 + σ2) * (1 / (Fintype.card U : ℝ) ^ 2 * S.depSum r) / S.T) := by
      ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    exact div_nonneg (mul_nonneg hM0 (mul_nonneg hN2 hL)) hTr.le

/-- **Theorem 1 with the printed constants**, for a finite environment. Under the hypotheses of
`var_le_printed`, [`MSE(Δ̂^r) ≤ 4e^{−2r/t_mix} + 8(1 + σ²) ((r + ℓ)/T) N^{−2} ∑_{i≁i'}
(p_i p_{i'})^{−1/2}`](goal). -/
theorem mse_le_printed {tmix σ2 : ℝ} (htm : 0 < tmix) (r : ℕ) (hr : tmix ≤ r)
    (hq : S.q = 1 / 2) (hσ : 0 ≤ σ2) (hB : M.MeanBounded) (hC : M.Causal)
    (hmix : M.Mixing (Real.exp (-1 / tmix))) (hcc : M.CondCov (Real.exp (-1 / tmix)))
    (hM2 : M.SecondMoment (1 + σ2)) :
    M.joint.E (fun z => (M.est r z - M.gate) ^ 2)
      ≤ 4 * Real.exp (-(2 * r) / tmix) + 8 * (1 + σ2) * ((r + S.ℓ : ℝ) / S.T)
        * ((1 / (Fintype.card U : ℝ) ^ 2) * S.depSum r) := by
  rw [E_sq_sub_eq]
  have hv := M.var_le_printed htm r hr hq hσ hB hC hmix hcc hM2
  have hb := pow_le_pow_left₀ (abs_nonneg _) (M.bias_le_exp hmix r) 2
  rw [sq_abs, mul_pow, ← Real.exp_natCast_mul] at hb
  have : ((2 : ℕ) : ℝ) * (-(r : ℝ) / tmix) = -(2 * r) / tmix := by push_cast; ring
  rw [this] at hb
  linarith

end Model

end JiaKallusYu
