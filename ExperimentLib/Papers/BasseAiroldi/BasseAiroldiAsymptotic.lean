/-
M41b: the asymptotic claims of Basse & Airoldi (2018, arXiv:1705.05752). See
`docs/notes/basse-airoldi-proof-check.md` §5 and §8.

* **Table 2** (§4.3, under `G(N, p)` with 1-local interference). For any sequence of populations
  whose size `N → ∞` and any choice of units, the expected number of effective treatments
  `E_G Eᵢ = 2(1 + p)^{N−1}` (`E_er_effective`) tends to `2e` at `p = 1/N`
  (`tendsto_E_card_effTreat_sparse`) and to `∞` at `p = 1/√N` (`tendsto_E_card_effTreat_dense`); the
  expected fraction of informative assignments `E_G Fᵢ = (1 − p/2)^{N−1}/2` (`E_er_fraction`) tends
  to `1/(2√e)` at `p = 1/N` (`tendsto_E_infoSet_frac_sparse`) and to `0` at `p = 1/√N`
  (`tendsto_E_infoSet_frac_dense`). All four limits are as printed. The appendix's intermediate
  "asymptotic equalities" `E_G Eᵢ ≈ 2e^{(N−1)/√N}` and `E_G Fᵢ ≈ e^{−√N/2}/2` at `p = 1/√N` are
  off by the factors `e^{−1/2}` and `e^{−1/8}` (the same slip as Example 3's dense case), which
  does not affect the limits; the proof uses the explicit bounds
  `(1 + 1/√N)^{N−1} ≥ e^{√N−1}` and `(1 − 1/(2√N))^{N−1} ≤ e^{−(√N−1)/2}`.
* **§2.2, the difference in means under complete randomization and no interference.** Neyman's
  exact variance (Causalean `Var_diffInMeans_eq_neyman`) gives `Var ≤ V_A/N_A + V_B/N_B`
  (`var_diffInMeans_le_neyman`), and for outcomes in `[lo, hi]` Popoviciu's inequality
  `∑ (Yᵢ − Ȳ)² ≤ N(hi − lo)²/4` (`sum_sq_sub_popMeanV_le`) gives the corrected finite bound
  `Var ≤ N(hi − lo)²/(4(N − 1)) · (1/N_A + 1/N_B)` (`var_diffInMeans_le_range`; B&A's estimator
  and Assumption 1: `var_dim_noInt_le`). **The printed last step `N/N_A + N/N_B ≤ 4` holds only
  for `N_A = N_B`** (`paper_step_le_four_iff`); in fact `N/N_A + N/N_B ≥ 4` always. The printed
  bound `Var ≤ 4M²/(N − 1)` itself survives whenever `N² ≤ 16 N_A N_B`, i.e.
  `N_A/N ∈ [0.067, 0.933]` (`var_dim_noInt_le_printed`; `M²/(N − 1)` when `N_A = N_B`,
  `var_dim_noInt_le_of_half`), and fails for `N_A = 1`, `N ≥ 28` (`var_dim_printed_bound_fails`).
* **The `O(1/N)` rate needs balance.** If `c N ≤ N_A ≤ (1 − c) N` then
  `Var ≤ (hi − lo)²/(cN)` (`var_diffInMeans_le_of_balanced`), so `Var = O(1/N)` along any
  sequence that is eventually balanced (`var_diffInMeans_isBigO`). Without balance it fails: with
  `N_A = 1` and half the treated outcomes at `a`, half at `b`, the variance is `((b − a)/2)²`
  for every even `N` (`var_dim_halves`), so it is not `O(1/N)` (`var_dim_rate_fails_unbalanced`).
* **Witnesses** (last section): every main theorem applied with its hypotheses discharged
  (`Fin (n + 1)` populations for Table 2; `N_A = ⌊N/2⌋`, `c = 1/4` for the rate).
-/
module

public import ExperimentLib.Papers.BasseAiroldi.BasseAiroldiNetwork
public import Causalean.Experimentation.TwoStageInterference.DesignBasedDifferenceInMeans
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### Table 2: limits of `E_G Eᵢ` and `E_G Fᵢ` under `G(N, p)` -/

section Table2

/-- [`0 ≤ 1/N`](goal) for [any `N`](hyp:N). -/
lemma one_div_natCast_nonneg (N : ℕ) : (0 : ℝ) ≤ 1 / N := by positivity

/-- [`1/N ≤ 1`](goal) for [any `N`](hyp:N) (with `1/0 = 0`). -/
lemma one_div_natCast_le_one (N : ℕ) : (1 : ℝ) / N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h

/-- [`0 ≤ 1/√N`](goal) for [any `N`](hyp:N). -/
lemma one_div_sqrt_natCast_nonneg (N : ℕ) : (0 : ℝ) ≤ 1 / Real.sqrt N := by positivity

/-- [`1/√N ≤ 1`](goal) for [any `N`](hyp:N) (with `1/0 = 0`). -/
lemma one_div_sqrt_natCast_le_one (N : ℕ) : 1 / Real.sqrt N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast h)
    rw [div_le_one (by linarith)]; exact this

/-- [`(1 + t/N)^{N−1} → eᵗ`](goal) for [any real `t`](hyp:t). -/
lemma tendsto_one_add_div_pow_pred (t : ℝ) :
    Tendsto (fun N : ℕ => (1 + t / N) ^ (N - 1)) atTop (𝓝 (Real.exp t)) := by
  have h1 := Real.tendsto_one_add_div_pow_exp t
  have h2 : Tendsto (fun N : ℕ => 1 + t / (N : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := t)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add this
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1, h2.eventually_ne one_ne_zero] with N hN hne
  simp only [Pi.div_apply]
  rw [div_eq_iff hne, ← pow_succ, Nat.sub_add_cancel hN]

/-- `e^{−1/2}/2 = 1/(2√e)`. -/
lemma exp_neg_half_div_two : Real.exp (-1 / 2) / 2 = 1 / (2 * Real.sqrt (Real.exp 1)) := by
  rw [← Real.exp_half, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
  field_simp

/-- **Table 2, sparse column, first row (closed form).** [`2(1 + 1/N)^{N−1} → 2e`](goal). -/
theorem tendsto_effective_sparse :
    Tendsto (fun N : ℕ => 2 * (1 + 1 / (N : ℝ)) ^ (N - 1)) atTop (𝓝 (2 * Real.exp 1)) :=
  (tendsto_one_add_div_pow_pred 1).const_mul 2

/-- **Table 2, sparse column, second row (closed form).**
[`(1 − (1/N)/2)^{N−1}/2 → 1/(2√e)`](goal). -/
theorem tendsto_fraction_sparse :
    Tendsto (fun N : ℕ => (1 / 2) * (1 - (1 / (N : ℝ)) / 2) ^ (N - 1)) atTop
      (𝓝 (1 / (2 * Real.sqrt (Real.exp 1)))) := by
  rw [← exp_neg_half_div_two, show Real.exp (-1 / 2) / 2 = 1 / 2 * Real.exp (-1 / 2) by ring]
  refine ((tendsto_one_add_div_pow_pred (-1 / 2)).const_mul (1 / 2)).congr fun N => ?_
  congr 2
  ring

/-- **Table 2, dense column, first row (closed form).** [`2(1 + 1/√N)^{N−1} → ∞`](goal). -/
theorem tendsto_effective_dense :
    Tendsto (fun N : ℕ => 2 * (1 + 1 / Real.sqrt N) ^ (N - 1)) atTop atTop := by
  have hs : Tendsto (fun N : ℕ => Real.sqrt N - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have he := Real.tendsto_exp_atTop.comp hs
  refine Tendsto.const_mul_atTop two_pos (tendsto_atTop_mono' _ ?_ he)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact one_add_inv_sqrt_pow_ge N hN

/-- `(1 − 1/(2√N))^{N−1} ≤ e^{−(√N − 1)/2}` for `N ≥ 1`. -/
lemma one_sub_inv_two_sqrt_pow_le (N : ℕ) (hN : 1 ≤ N) :
    (1 - 1 / Real.sqrt N / 2) ^ (N - 1) ≤ Real.exp (-(Real.sqrt N - 1) / 2) := by
  set s := Real.sqrt N with hs_def
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hss : s ^ 2 = N := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ 1 - 1 / s / 2 := by
    have : 1 / s ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
    linarith
  calc (1 - 1 / s / 2) ^ (N - 1) ≤ Real.exp (-(1 / s / 2)) ^ (N - 1) :=
        pow_le_pow_left₀ hx0 (by linarith [Real.add_one_le_exp (-(1 / s / 2))]) _
    _ = Real.exp (((N - 1 : ℕ) : ℝ) * -(1 / s / 2)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-(s - 1) / 2) := by
        rw [Real.exp_le_exp, Nat.cast_sub hN, Nat.cast_one, ← hss]
        have hs0 : 0 < s := by linarith
        rw [show (s ^ 2 - 1) * -(1 / s / 2) = -(s - 1 / s) / 2 by field_simp]
        have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs1
        linarith

/-- **Table 2, dense column, second row (closed form).**
[`(1 − (1/√N)/2)^{N−1}/2 → 0`](goal). -/
theorem tendsto_fraction_dense :
    Tendsto (fun N : ℕ => (1 / 2) * (1 - 1 / Real.sqrt N / 2) ^ (N - 1)) atTop (𝓝 0) := by
  have hs : Tendsto (fun N : ℕ => -(Real.sqrt N - 1) / 2) atTop atBot := by
    have h := tendsto_atTop_add_const_right _ (-1 : ℝ)
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 := (tendsto_neg_atTop_atBot.comp h).atBot_div_const (by norm_num : (0 : ℝ) < 2)
    refine h2.congr fun N => ?_
    simp [sub_eq_add_neg]
  have hup := (Real.tendsto_exp_atBot.comp hs).const_mul (1 / 2)
  rw [mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    have : 1 / Real.sqrt N ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
    exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact mul_le_mul_of_nonneg_left (one_sub_inv_two_sqrt_pow_le N hN) (by norm_num)

variable {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]

/-- **Table 2: `E_G Eᵢ → 2e` at `p = 1/N`.** For [a sequence of populations whose size tends to
infinity](hyp:U,hU) and [a unit of each](hyp:i), under `G(N, 1/N)` with 1-local interference
[the expected number of effective treatments of the unit tends to `2e`](goal). -/
theorem tendsto_E_card_effTreat_sparse (i : ∀ n, U n)
    (hU : Tendsto (fun n => Fintype.card (U n)) atTop atTop) :
    Tendsto (fun n => (design (C := Edge (U n)) (1 / Fintype.card (U n))
        (one_div_natCast_nonneg _) (one_div_natCast_le_one _)).E
        (fun ω => ((effTreat (cnb ω (i n))).card : ℝ))) atTop (𝓝 (2 * Real.exp 1)) :=
  (tendsto_effective_sparse.comp hU).congr fun n => (E_er_effective _ _ _ (i n)).symm

/-- **Table 2: `E_G Eᵢ → ∞` at `p = 1/√N`.** For [a sequence of populations whose size tends to
infinity](hyp:U,hU) and [a unit of each](hyp:i), under `G(N, 1/√N)` with 1-local interference
[the expected number of effective treatments of the unit tends to infinity](goal). -/
theorem tendsto_E_card_effTreat_dense (i : ∀ n, U n)
    (hU : Tendsto (fun n => Fintype.card (U n)) atTop atTop) :
    Tendsto (fun n => (design (C := Edge (U n)) (1 / Real.sqrt (Fintype.card (U n)))
        (one_div_sqrt_natCast_nonneg _) (one_div_sqrt_natCast_le_one _)).E
        (fun ω => ((effTreat (cnb ω (i n))).card : ℝ))) atTop atTop :=
  (tendsto_effective_dense.comp hU).congr fun n => (E_er_effective _ _ _ (i n)).symm

/-- **Table 2: `E_G Fᵢ → 1/(2√e)` at `p = 1/N`.** For [a sequence of populations whose size
tends to infinity](hyp:U,hU), [a unit of each](hyp:i) and [an assignment of each](hyp:z), under
`G(N, 1/N)` with 1-local interference and the Bernoulli design, [the expected fraction of
informative assignments for `Yᵢ(Z)` tends to `1/(2√e)`](goal). -/
theorem tendsto_E_infoSet_frac_sparse (i : ∀ n, U n) (z : ∀ n, U n → Bool)
    (hU : Tendsto (fun n => Fintype.card (U n)) atTop atTop) :
    Tendsto (fun n => (design (C := Edge (U n)) (1 / Fintype.card (U n))
        (one_div_natCast_nonneg _) (one_div_natCast_le_one _)).E
        (fun ω => ((infoSet (bd (U n)) (cnb ω (i n)) (z n)).card : ℝ) / 2 ^ Fintype.card (U n)))
      atTop (𝓝 (1 / (2 * Real.sqrt (Real.exp 1)))) :=
  (tendsto_fraction_sparse.comp hU).congr fun n => (E_er_fraction _ _ _ (i n) (z n)).symm

/-- **Table 2: `E_G Fᵢ → 0` at `p = 1/√N`.** For [a sequence of populations whose size tends to
infinity](hyp:U,hU), [a unit of each](hyp:i) and [an assignment of each](hyp:z), under
`G(N, 1/√N)` with 1-local interference and the Bernoulli design, [the expected fraction of
informative assignments for `Yᵢ(Z)` tends to `0`](goal). -/
theorem tendsto_E_infoSet_frac_dense (i : ∀ n, U n) (z : ∀ n, U n → Bool)
    (hU : Tendsto (fun n => Fintype.card (U n)) atTop atTop) :
    Tendsto (fun n => (design (C := Edge (U n)) (1 / Real.sqrt (Fintype.card (U n)))
        (one_div_sqrt_natCast_nonneg _) (one_div_sqrt_natCast_le_one _)).E
        (fun ω => ((infoSet (bd (U n)) (cnb ω (i n)) (z n)).card : ℝ) / 2 ^ Fintype.card (U n)))
      atTop (𝓝 0) :=
  (tendsto_fraction_dense.comp hU).congr fun n => (E_er_fraction _ _ _ (i n) (z n)).symm

end Table2

/-! ### §2.2: the difference in means under complete randomization, no interference -/

section Section22

open Causalean.Experimentation.DesignBased.DifferenceInMeans

variable {n : ℕ}

/-- **Popoviciu's inequality (sum form).** For [outcomes](hyp:a) [in `[lo, hi]`](hyp:h),
[`∑ⱼ (aⱼ − ā)² ≤ n(hi − lo)²/4`](goal). -/
lemma sum_sq_sub_popMeanV_le (a : Fin n → ℝ) {lo hi : ℝ} (h : ∀ j, lo ≤ a j ∧ a j ≤ hi) :
    ∑ j, (a j - popMeanV a) ^ 2 ≤ n * (hi - lo) ^ 2 / 4 := by
  set m := (lo + hi) / 2 with hm
  set abar := popMeanV a with habar
  have hsum : ∑ j, (a j - abar) = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, habar, popMeanV]
      field_simp
      ring
  have key : ∑ j, (a j - m) ^ 2 = ∑ j, (a j - abar) ^ 2 + n * (abar - m) ^ 2 := by
    have e : ∀ j, (a j - m) ^ 2
        = (a j - abar) ^ 2 + 2 * (abar - m) * (a j - abar) + (abar - m) ^ 2 := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hle : ∑ j, (a j - m) ^ 2 ≤ ∑ _j : Fin n, ((hi - lo) / 2) ^ 2 :=
    Finset.sum_le_sum fun j _ => sq_le_sq' (by rw [hm]; linarith [(h j).1, (h j).2])
      (by rw [hm]; linarith [(h j).1, (h j).2])
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have h0 : 0 ≤ (n : ℝ) * (abar - m) ^ 2 := by positivity
  have e2 : (n : ℝ) * ((hi - lo) / 2) ^ 2 = n * (hi - lo) ^ 2 / 4 := by ring
  linarith

/-- The finite-population variance with denominator `n − 1` (`S1`, B&A's `V_A`) of [outcomes in
`[lo, hi]`](hyp:a,h) on [at least two units](hyp:hn) is [at most
`n(hi − lo)²/(4(n − 1))`](goal). -/
lemma S1_le (a : Fin n → ℝ) (hn : 2 ≤ n) {lo hi : ℝ} (h : ∀ j, lo ≤ a j ∧ a j ≤ hi) :
    S1 a ≤ n * (hi - lo) ^ 2 / (4 * (n - 1)) := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold S1
  rw [show (n : ℝ) * (hi - lo) ^ 2 / (4 * (n - 1)) = n * (hi - lo) ^ 2 / 4 / (n - 1) by
    field_simp]
  exact div_le_div_of_nonneg_right (sum_sq_sub_popMeanV_le a h) hn1.le

/-- The same bound for `S0` (B&A's `V_B`), which has the same definition. -/
lemma S0_le (b : Fin n → ℝ) (hn : 2 ≤ n) {lo hi : ℝ} (h : ∀ j, lo ≤ b j ∧ b j ≤ hi) :
    S0 b ≤ n * (hi - lo) ^ 2 / (4 * (n - 1)) := S1_le b hn h

lemma Stau_nonneg (a b : Fin n → ℝ) (hn : 1 ≤ n) : 0 ≤ Stau a b := by
  unfold Stau
  have : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  positivity

/-- **Neyman's conservative bound (B&A §2.2, first inequality).** Under complete randomization
with [`0 < N_A < N`](hyp:hK,hKn) and [no interference (treated and control outcomes
`Y1`, `Y0`)](hyp:Y1,Y0), [`Var(DIM) ≤ V_A/N_A + V_B/N_B`](goal). -/
theorem var_diffInMeans_le_neyman {K : ℕ} (hK : 0 < K) (hKn : K < n) (Y1 Y0 : Fin n → ℝ) :
    (completeRandomization (V := Fin n) K (by simpa using hKn.le)).Var (diffInMeans K Y1 Y0)
      ≤ S1 Y1 / K + S0 Y0 / (n - K) := by
  rw [Var_diffInMeans_eq_neyman hK hKn]
  have : 0 ≤ Stau Y1 Y0 / n := div_nonneg (Stau_nonneg Y1 Y0 (by omega)) (Nat.cast_nonneg _)
  linarith

/-- **§2.2, corrected finite bound.** Under complete randomization with
[`0 < N_A < N`](hyp:hK,hKn) and [no interference](hyp:Y1,Y0), if [all treated and control
outcomes lie in `[lo, hi]`](hyp:h1,h0) then
[`Var(DIM) ≤ N(hi − lo)²/(4(N − 1)) · (1/N_A + 1/N_B)`](goal). -/
theorem var_diffInMeans_le_range {K : ℕ} (hK : 0 < K) (hKn : K < n) (Y1 Y0 : Fin n → ℝ)
    {lo hi : ℝ} (h1 : ∀ i, lo ≤ Y1 i ∧ Y1 i ≤ hi) (h0 : ∀ i, lo ≤ Y0 i ∧ Y0 i ≤ hi) :
    (completeRandomization (V := Fin n) K (by simpa using hKn.le)).Var (diffInMeans K Y1 Y0)
      ≤ n * (hi - lo) ^ 2 / (4 * (n - 1)) * (1 / K + 1 / (n - K)) := by
  refine (var_diffInMeans_le_neyman hK hKn Y1 Y0).trans ?_
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hLr : (0 : ℝ) < n - K := by
    have : (K : ℝ) < n := by exact_mod_cast hKn
    linarith
  have a1 := div_le_div_of_nonneg_right (S1_le Y1 (by omega) h1) hKr.le
  have a0 := div_le_div_of_nonneg_right (S0_le Y0 (by omega) h0) hLr.le
  have e : (n : ℝ) * (hi - lo) ^ 2 / (4 * (n - 1)) * (1 / K + 1 / (n - K))
      = n * (hi - lo) ^ 2 / (4 * (n - 1)) / K + n * (hi - lo) ^ 2 / (4 * (n - 1)) / (n - K) := by
    ring
  linarith

/-- **§2.2, the paper's last step holds only under balance.** For [arm sizes
`N_A, N_B > 0`](hyp:hA,hB), [`N/N_A + N/N_B ≤ 4` iff `N_A = N_B`](goal) (`N = N_A + N_B`); in
fact `N/N_A + N/N_B = 4 + (N_A − N_B)²/(N_A N_B) ≥ 4` always. -/
theorem paper_step_le_four_iff {NA NB : ℝ} (hA : 0 < NA) (hB : 0 < NB) :
    (NA + NB) / NA + (NA + NB) / NB ≤ 4 ↔ NA = NB := by
  have e : (NA + NB) / NA + (NA + NB) / NB = 4 + (NA - NB) ^ 2 / (NA * NB) := by
    field_simp; ring
  rw [e]
  constructor
  · intro h
    have h2 : (NA - NB) ^ 2 / (NA * NB) ≤ 0 := by linarith
    rw [div_le_iff₀ (by positivity), zero_mul] at h2
    nlinarith [sq_nonneg (NA - NB)]
  · rintro rfl; simp

/-- `4 ≤ N/N_A + N/N_B` for [positive arm sizes](hyp:hA,hB) ([the inequality](goal)). -/
lemma four_le_paper_step {NA NB : ℝ} (hA : 0 < NA) (hB : 0 < NB) :
    4 ≤ (NA + NB) / NA + (NA + NB) / NB := by
  have e : (NA + NB) / NA + (NA + NB) / NB = 4 + (NA - NB) ^ 2 / (NA * NB) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ (NA - NB) ^ 2 / (NA * NB) := by positivity
  linarith

/-- **The `O(1/N)` rate under balance, finite form.** Under complete randomization of
[`N_A` of](hyp:K,hKn) [`N > 0`](hyp:hn) units with [`cN ≤ N_A ≤ (1 − c)N` for some
`c > 0`](hyp:hc,hbal) and [no interference](hyp:Y1,Y0), if [all outcomes lie in
`[lo, hi]`](hyp:h1,h0) then [`Var(DIM) ≤ (hi − lo)²/(cN)`](goal). -/
theorem var_diffInMeans_le_of_balanced {K : ℕ} (hKn : K ≤ n) (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (hbal : c * n ≤ K ∧ (K : ℝ) ≤ (1 - c) * n) (Y1 Y0 : Fin n → ℝ) {lo hi : ℝ}
    (h1 : ∀ i, lo ≤ Y1 i ∧ Y1 i ≤ hi) (h0 : ∀ i, lo ≤ Y0 i ∧ Y0 i ≤ hi) :
    (completeRandomization (V := Fin n) K (by simpa using hKn)).Var (diffInMeans K Y1 Y0)
      ≤ (hi - lo) ^ 2 / (c * n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcn : 0 < c * n := by positivity
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le hcn hbal.1
    exact_mod_cast this
  have hKlt : K < n := by
    have : (K : ℝ) < n := by linarith [hbal.2]
    exact_mod_cast this
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  refine (var_diffInMeans_le_range hK0 hKlt Y1 Y0 h1 h0).trans ?_
  have hB : 0 ≤ (n : ℝ) * (hi - lo) ^ 2 / (4 * (n - 1)) :=
    div_nonneg (by positivity) (by linarith)
  have i1 : 1 / (K : ℝ) ≤ 1 / (c * n) := one_div_le_one_div_of_le hcn hbal.1
  have i2 : 1 / ((n : ℝ) - K) ≤ 1 / (c * n) := one_div_le_one_div_of_le hcn (by linarith [hbal.2])
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hsum : 1 / (K : ℝ) + 1 / ((n : ℝ) - K) ≤ 2 / (c * n) := by
    have : 2 / (c * n) = 1 / (c * n) + 1 / (c * n) := by ring
    linarith
  calc (n : ℝ) * (hi - lo) ^ 2 / (4 * (n - 1)) * (1 / K + 1 / (n - K))
      ≤ n * (hi - lo) ^ 2 / (4 * (n - 1)) * (2 / (c * n)) := mul_le_mul_of_nonneg_left hsum hB
    _ = (hi - lo) ^ 2 / (2 * c * (n - 1)) := by field_simp; ring
    _ ≤ (hi - lo) ^ 2 / (c * n) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hcn (by nlinarith)

/-- **The `O(1/N)` rate under balance (B&A §2.2).** For [treated counts `K n ≤ n`](hyp:K,hK) on
`n` units that are [eventually balanced, `cn ≤ K n ≤ (1 − c)n` with `c > 0`](hyp:hc,hbal), and
[no-interference outcomes](hyp:Y1,Y0) [in a fixed interval `[lo, hi]`](hyp:h1,h0), [the
complete-randomization variance of the difference in means is `O(1/n)`](goal). -/
theorem var_diffInMeans_isBigO {K : ℕ → ℕ} (hK : ∀ n, K n ≤ n) {c : ℝ} (hc : 0 < c)
    (hbal : ∀ᶠ n : ℕ in atTop, c * n ≤ K n ∧ (K n : ℝ) ≤ (1 - c) * n)
    (Y1 Y0 : ∀ n, Fin n → ℝ) {lo hi : ℝ} (h1 : ∀ n i, lo ≤ Y1 n i ∧ Y1 n i ≤ hi)
    (h0 : ∀ n i, lo ≤ Y0 n i ∧ Y0 n i ≤ hi) :
    (fun n => (completeRandomization (V := Fin n) (K n) (by simpa using hK n)).Var
        (diffInMeans (K n) (Y1 n) (Y0 n))) =O[atTop] (fun n : ℕ => (1 : ℝ) / n) := by
  refine Asymptotics.IsBigO.of_bound ((hi - lo) ^ 2 / c) ?_
  filter_upwards [hbal, eventually_gt_atTop 0] with n hb hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (FiniteDesign.Var_nonneg _ _),
    abs_of_nonneg (one_div_natCast_nonneg n)]
  calc _ ≤ (hi - lo) ^ 2 / (c * n) :=
        var_diffInMeans_le_of_balanced (hK n) hn hc hb (Y1 n) (Y0 n) (h1 n) (h0 n)
    _ = (hi - lo) ^ 2 / c * (1 / n) := by rw [div_mul_div_comm, mul_one]

/-! #### Without balance: one treated unit -/

/-- With [one treated unit](goal) among [at least two](hyp:hn), [treated outcomes](hyp:Y1) and
[constant control outcomes](hyp:c), [`Var(DIM) = (1/N)∑ⱼ (Y1ⱼ − Ȳ1)²`](goal), the population
variance of `Y1` (denominator `N`). -/
lemma var_diffInMeans_one_const (hn : 2 ≤ n) (Y1 : Fin n → ℝ) (c : ℝ) :
    (completeRandomization (V := Fin n) 1 (by rw [Fintype.card_fin]; omega)).Var
        (diffInMeans 1 Y1 (fun _ => c)) = (∑ j, (Y1 j - popMeanV Y1) ^ 2) / n := by
  rw [Var_diffInMeans_eq_neyman (by norm_num) (by omega)]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmean : popMeanV (fun _ : Fin n => c) = c := by
    unfold popMeanV
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hS0 : S0 (fun _ : Fin n => c) = 0 := by
    unfold S0; rw [hmean]; simp
  have hStau : Stau Y1 (fun _ => c) = S1 Y1 := by
    unfold Stau S1; rw [hmean]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hS0, hStau]
  unfold S1
  field_simp
  ring

/-- Two-valued outcomes on `2m` units: [the first `m` units have `a`, the rest `b`](goal). -/
def halves (m : ℕ) (a b : ℝ) : Fin (2 * m) → ℝ := fun j => if (j : ℕ) < m then a else b

lemma sum_halves (m : ℕ) (a b : ℝ) : ∑ j, halves m a b j = m * a + m * b := by
  unfold halves
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then a else b) (2 * m), two_mul,
    Finset.sum_range_add]
  have h1 : ∑ x ∈ range m, (if x < m then a else b) = ∑ _x ∈ range m, a :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.mp hx]
  have h2 : ∑ x ∈ range m, (if m + x < m then a else b) = ∑ _x ∈ range m, b :=
    Finset.sum_congr rfl fun x _ => by simp
  rw [h1, h2, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]

lemma popMeanV_halves {m : ℕ} (hm : 0 < m) (a b : ℝ) : popMeanV (halves m a b) = (a + b) / 2 := by
  unfold popMeanV
  rw [sum_halves]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

/-- **Without balance the variance does not shrink.** With [one treated unit among
`2m ≥ 2`](hyp:m,hm), [treated outcomes `a` on half the units and `b` on the other
half](hyp:a,b) and [constant control outcomes](hyp:c), [`Var(DIM) = ((b − a)/2)²` for every
`m`](goal). -/
theorem var_dim_halves (m : ℕ) (hm : 0 < m) (a b c : ℝ) :
    (completeRandomization (V := Fin (2 * m)) 1 (by rw [Fintype.card_fin]; omega)).Var
        (diffInMeans 1 (halves m a b) (fun _ => c)) = ((b - a) / 2) ^ 2 := by
  rw [var_diffInMeans_one_const (by omega), popMeanV_halves hm]
  have e : ∀ j, (halves m a b j - (a + b) / 2) ^ 2 = ((b - a) / 2) ^ 2 := fun j => by
    unfold halves; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : ((2 * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  field_simp

end Section22

/-! ### §2.2 in B&A's terms: their estimator under Assumption 2 -/

section Paper22

open Causalean.Experimentation.DesignBased.DifferenceInMeans

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [no-interference schedule](goal) (B&A Assumption 2, `Yᵢ(Z) = Yᵢ(Zᵢ)`) with [treated and
control outcomes](hyp:Y1,Y0). -/
def noIntSched (Y1 Y0 : U → ℝ) : U → (U → Bool) → ℝ := fun i z => if z i then Y1 i else Y0 i

/-- Under no interference, [B&A's estimator (1) applied to the observed outcomes is Causalean's
difference in means](goal), for [any treated count and treated set](hyp:K,S) and
[outcomes](hyp:Y1,Y0). -/
lemma estimate_dimObs_noIntSched (K : ℕ) (Y1 Y0 : U → ℝ) (S : {S : Finset U // S.card = K}) :
    estimate (crdAssign K) (dimObs K) (noIntSched Y1 Y0) S = diffInMeans K Y1 Y0 S := by
  unfold estimate obs dimObs noIntSched crdAssign
    Causalean.Experimentation.TwoStageInterference.crdToBoolOn diffInMeans treatedMean controlMean
  congr 2 <;> exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S.1 <;> simp [hi]

/-- Under no interference [the variance of B&A's estimator is that of the difference in
means](goal), for [`N_A ≤ N`](hyp:hKn) and [outcomes](hyp:Y1,Y0). -/
lemma var_estimate_noIntSched {n K : ℕ} (hKn : K ≤ n) (Y1 Y0 : Fin n → ℝ) :
    (completeRandomization (V := Fin n) K (by simpa using hKn)).Var
        (estimate (crdAssign K) (dimObs K) (noIntSched Y1 Y0))
      = (completeRandomization (V := Fin n) K (by simpa using hKn)).Var
        (diffInMeans K Y1 Y0) := by
  congr 1
  exact funext (estimate_dimObs_noIntSched K Y1 Y0)

/-- **B&A §2.2, corrected.** Under complete randomization with [`0 < N_A < N`](hyp:hK,hKn), no
interference (B&A Assumption 2: [the schedule `noIntSched Y1 Y0`](hyp:Y1,Y0)) and [outcomes in
`(0, M)`](hyp:h1,h0) (Assumption 1), [the variance of the estimator (1) is at most
`N M²/(4(N − 1)) · (1/N_A + 1/N_B)`](goal). -/
theorem var_dim_noInt_le {n K : ℕ} (hK : 0 < K) (hKn : K < n) (Y1 Y0 : Fin n → ℝ) {M : ℝ}
    (h1 : ∀ i, Y1 i ∈ Set.Ioo 0 M) (h0 : ∀ i, Y0 i ∈ Set.Ioo 0 M) :
    (completeRandomization (V := Fin n) K (by simpa using hKn.le)).Var
        (estimate (crdAssign K) (dimObs K) (noIntSched Y1 Y0))
      ≤ n * M ^ 2 / (4 * (n - 1)) * (1 / K + 1 / (n - K)) := by
  rw [var_estimate_noIntSched hKn.le]
  have h := var_diffInMeans_le_range hK hKn Y1 Y0 (lo := 0) (hi := M)
    (fun i => ⟨(h1 i).1.le, (h1 i).2.le⟩) (fun i => ⟨(h0 i).1.le, (h0 i).2.le⟩)
  rwa [sub_zero] at h

/-- The bound of `var_dim_noInt_le` as `M²/(N − 1) · N²/(4 N_A N_B)`, for
[`0 < N_A < N`](hyp:hK,hKn) ([the identity](goal)). -/
lemma var_dim_bound_eq {n K : ℕ} (hK : 0 < K) (hKn : K < n) (M : ℝ) :
    (n : ℝ) * M ^ 2 / (4 * (n - 1)) * (1 / K + 1 / (n - K))
      = M ^ 2 / (n - 1) * (n ^ 2 / (4 * K * (n - K))) := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hLr : (n : ℝ) - K ≠ 0 := by
    have : (K : ℝ) < n := by exact_mod_cast hKn
    linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  field_simp
  ring

/-- **B&A §2.2: the printed bound `Var ≤ 4M²/(N − 1)` holds when the design is not too
unbalanced.** Under complete randomization with [`0 < N_A < N`](hyp:hK,hKn), [no
interference](hyp:Y1,Y0), [outcomes in `(0, M)`](hyp:h1,h0) and [`N² ≤ 16 N_A N_B`](hyp:hbal)
(`N_A/N ∈ [(2 − √3)/4, (2 + √3)/4] ≈ [0.067, 0.933]`), [`Var ≤ 4M²/(N − 1)`](goal). The printed
proof (`N/N_A + N/N_B ≤ 4`) covers only `N_A = N_B` (`paper_step_le_four_iff`); Popoviciu's
`M²/4` in place of the paper's `M²` pays for the rest. -/
theorem var_dim_noInt_le_printed {n K : ℕ} (hK : 0 < K) (hKn : K < n) (Y1 Y0 : Fin n → ℝ) {M : ℝ}
    (h1 : ∀ i, Y1 i ∈ Set.Ioo 0 M) (h0 : ∀ i, Y0 i ∈ Set.Ioo 0 M)
    (hbal : (n : ℝ) ^ 2 ≤ 16 * K * (n - K)) :
    (completeRandomization (V := Fin n) K (by simpa using hKn.le)).Var
        (estimate (crdAssign K) (dimObs K) (noIntSched Y1 Y0)) ≤ 4 * M ^ 2 / (n - 1) := by
  refine (var_dim_noInt_le hK hKn Y1 Y0 h1 h0).trans ?_
  rw [var_dim_bound_eq hK hKn]
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hLr : (0 : ℝ) < n - K := by
    have : (K : ℝ) < n := by exact_mod_cast hKn
    linarith
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hq : (n : ℝ) ^ 2 / (4 * K * (n - K)) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc M ^ 2 / (n - 1) * (n ^ 2 / (4 * K * (n - K))) ≤ M ^ 2 / (n - 1) * 4 :=
        mul_le_mul_of_nonneg_left hq (div_nonneg (sq_nonneg _) hn1.le)
    _ = 4 * M ^ 2 / (n - 1) := by ring

/-- **B&A §2.2 under balance, sharpened.** Under complete randomization with
[`N_A = N_B`](hyp:hK,hbal), [no interference](hyp:Y1,Y0) and [outcomes in `(0, M)`](hyp:h1,h0), [`Var ≤ M²/(N − 1)`](goal), a
quarter of the printed bound. -/
theorem var_dim_noInt_le_of_half {n K : ℕ} (hK : 0 < K) (hbal : 2 * K = n) (Y1 Y0 : Fin n → ℝ)
    {M : ℝ}
    (h1 : ∀ i, Y1 i ∈ Set.Ioo 0 M) (h0 : ∀ i, Y0 i ∈ Set.Ioo 0 M) :
    (completeRandomization (V := Fin n) K (by simp; omega)).Var
        (estimate (crdAssign K) (dimObs K) (noIntSched Y1 Y0)) ≤ M ^ 2 / (n - 1) := by
  have hKn : K < n := by omega
  refine (var_dim_noInt_le hK hKn Y1 Y0 h1 h0).trans (le_of_eq ?_)
  rw [var_dim_bound_eq hK hKn]
  have hn : (n : ℝ) = 2 * K := by exact_mod_cast hbal.symm
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [show (n : ℝ) ^ 2 / (4 * K * (n - K)) = 1 by rw [hn]; field_simp; ring, mul_one]

/-- **B&A §2.2: the printed bound fails without balance.** With [`M > 0`](hyp:hM), one treated
unit among [`N = 2m ≥ 28`](hyp:m,hm), treated outcomes `M/10` and `9M/10` on the two halves and
control outcomes `M/2` ([all in `(0, M)`](goal)), [the variance is `4M²/25 > 4M²/(N − 1)`](goal). -/
theorem var_dim_printed_bound_fails {M : ℝ} (hM : 0 < M) (m : ℕ) (hm : 14 ≤ m) :
    (∀ j, halves m (M / 10) (9 * M / 10) j ∈ Set.Ioo 0 M) ∧ M / 2 ∈ Set.Ioo 0 M ∧
      4 * M ^ 2 / (((2 * m : ℕ) : ℝ) - 1) <
        (completeRandomization (V := Fin (2 * m)) 1 (by rw [Fintype.card_fin]; omega)).Var
          (estimate (crdAssign 1) (dimObs 1)
            (noIntSched (halves m (M / 10) (9 * M / 10)) (fun _ => M / 2))) := by
  refine ⟨fun j => ?_, ⟨by linarith, by linarith⟩, ?_⟩
  · unfold halves; split_ifs <;> constructor <;> linarith
  rw [var_estimate_noIntSched (by omega), var_dim_halves m (by omega)]
  have h27 : (27 : ℝ) ≤ ((2 * m : ℕ) : ℝ) - 1 := by
    have : (28 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 28 ≤ 2 * m by omega)
    linarith
  calc 4 * M ^ 2 / (((2 * m : ℕ) : ℝ) - 1) ≤ 4 * M ^ 2 / 27 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h27
    _ < ((9 * M / 10 - M / 10) / 2) ^ 2 := by nlinarith [sq_pos_of_pos hM]

/-- **B&A §2.2: the `O(1/N)` rate needs balance.** With [`M > 0`](hyp:hM), one treated unit among
`N = 2(m + 1)`, treated outcomes `M/4` and `3M/4` on the two halves and control outcomes `M/2`
([all in `(0, M)`](goal)), [the variance of B&A's estimator is not `O(1/N)`](goal): it equals
`M²/16` for every `N` (`var_dim_halves`). -/
theorem var_dim_rate_fails_unbalanced {M : ℝ} (hM : 0 < M) :
    (∀ m (j : Fin (2 * (m + 1))), halves (m + 1) (M / 4) (3 * M / 4) j ∈ Set.Ioo 0 M) ∧
      M / 2 ∈ Set.Ioo 0 M ∧
      ¬ (fun m : ℕ => (completeRandomization (V := Fin (2 * (m + 1))) 1
            (by rw [Fintype.card_fin]; omega)).Var
          (estimate (crdAssign 1) (dimObs 1)
            (noIntSched (halves (m + 1) (M / 4) (3 * M / 4)) (fun _ => M / 2))))
        =O[atTop] (fun m : ℕ => 1 / ((2 * (m + 1) : ℕ) : ℝ)) := by
  refine ⟨fun m j => ?_, ⟨by linarith, by linarith⟩, fun h => ?_⟩
  · unfold halves; split_ifs <;> constructor <;> linarith
  have hf : (fun m : ℕ => (completeRandomization (V := Fin (2 * (m + 1))) 1
            (by rw [Fintype.card_fin]; omega)).Var
          (estimate (crdAssign 1) (dimObs 1)
            (noIntSched (halves (m + 1) (M / 4) (3 * M / 4)) (fun _ => M / 2))))
      = fun _ => (M / 4) ^ 2 := funext fun m => by
    rw [var_estimate_noIntSched (by omega), var_dim_halves (m + 1) (by omega)]
    ring
  have hg : Tendsto (fun m : ℕ => 1 / ((2 * (m + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun m => show id m ≤ 2 * (m + 1) by simp only [id]; omega)
        tendsto_id)
  have ht := h.trans_tendsto hg
  rw [hf, tendsto_const_nhds_iff] at ht
  have : 0 < (M / 4) ^ 2 := by positivity
  linarith

end Paper22

/-! ### Witnesses: every main theorem's hypotheses are satisfiable -/

section Witnesses

open Causalean.Experimentation.DesignBased.DifferenceInMeans

/-- [`|Fin (n + 1)| → ∞`](goal). -/
lemma tendsto_card_fin_succ : Tendsto (fun n => Fintype.card (Fin (n + 1))) atTop atTop := by
  simpa using tendsto_add_atTop_nat 1

/-- `tendsto_E_card_effTreat_sparse` on [the populations `Fin (n + 1)` and unit `0`](goal). -/
theorem tendsto_E_card_effTreat_sparse_witness :
    Tendsto (fun n => (design (C := Edge (Fin (n + 1))) (1 / Fintype.card (Fin (n + 1)))
        (one_div_natCast_nonneg _) (one_div_natCast_le_one _)).E
        (fun ω => ((effTreat (cnb ω 0)).card : ℝ))) atTop (𝓝 (2 * Real.exp 1)) :=
  tendsto_E_card_effTreat_sparse (U := fun n => Fin (n + 1)) (fun _ => 0) tendsto_card_fin_succ

/-- `tendsto_E_card_effTreat_dense` on [the populations `Fin (n + 1)` and unit `0`](goal). -/
theorem tendsto_E_card_effTreat_dense_witness :
    Tendsto (fun n => (design (C := Edge (Fin (n + 1)))
        (1 / Real.sqrt (Fintype.card (Fin (n + 1))))
        (one_div_sqrt_natCast_nonneg _) (one_div_sqrt_natCast_le_one _)).E
        (fun ω => ((effTreat (cnb ω 0)).card : ℝ))) atTop atTop :=
  tendsto_E_card_effTreat_dense (U := fun n => Fin (n + 1)) (fun _ => 0) tendsto_card_fin_succ

/-- `tendsto_E_infoSet_frac_sparse` on [the populations `Fin (n + 1)`, unit `0`, all-treated
assignment](goal). -/
theorem tendsto_E_infoSet_frac_sparse_witness :
    Tendsto (fun n => (design (C := Edge (Fin (n + 1))) (1 / Fintype.card (Fin (n + 1)))
        (one_div_natCast_nonneg _) (one_div_natCast_le_one _)).E
        (fun ω => ((infoSet (bd (Fin (n + 1))) (cnb ω 0) (fun _ => true)).card : ℝ)
          / 2 ^ Fintype.card (Fin (n + 1))))
      atTop (𝓝 (1 / (2 * Real.sqrt (Real.exp 1)))) :=
  tendsto_E_infoSet_frac_sparse (U := fun n => Fin (n + 1)) (fun _ => 0) (fun _ _ => true)
    tendsto_card_fin_succ

/-- `tendsto_E_infoSet_frac_dense` on [the populations `Fin (n + 1)`, unit `0`, all-treated
assignment](goal). -/
theorem tendsto_E_infoSet_frac_dense_witness :
    Tendsto (fun n => (design (C := Edge (Fin (n + 1)))
        (1 / Real.sqrt (Fintype.card (Fin (n + 1))))
        (one_div_sqrt_natCast_nonneg _) (one_div_sqrt_natCast_le_one _)).E
        (fun ω => ((infoSet (bd (Fin (n + 1))) (cnb ω 0) (fun _ => true)).card : ℝ)
          / 2 ^ Fintype.card (Fin (n + 1))))
      atTop (𝓝 0) :=
  tendsto_E_infoSet_frac_dense (U := fun n => Fin (n + 1)) (fun _ => 0) (fun _ _ => true)
    tendsto_card_fin_succ

/-- `var_dim_noInt_le` (hence `var_diffInMeans_le_range`) on [two units, one treated, outcomes
`1/4` and `3/4` in `(0, 1)`](goal). -/
theorem var_dim_noInt_le_witness :
    (completeRandomization (V := Fin 2) 1 (by simp)).Var
        (estimate (crdAssign 1) (dimObs 1) (noIntSched (fun _ => 1 / 4) (fun _ => 3 / 4)))
      ≤ ((2 : ℕ) : ℝ) * 1 ^ 2 / (4 * (((2 : ℕ) : ℝ) - 1))
        * (1 / ((1 : ℕ) : ℝ) + 1 / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) :=
  var_dim_noInt_le (n := 2) (K := 1) one_pos (by norm_num) _ _ (M := 1)
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => ⟨by norm_num, by norm_num⟩)

/-- `var_dim_noInt_le_printed` on [two units, one treated (`N² = 4 ≤ 16 = 16 N_A N_B`)](goal). -/
theorem var_dim_noInt_le_printed_witness :
    (completeRandomization (V := Fin 2) 1 (by simp)).Var
        (estimate (crdAssign 1) (dimObs 1) (noIntSched (fun _ => 1 / 4) (fun _ => 3 / 4)))
      ≤ 4 * 1 ^ 2 / (((2 : ℕ) : ℝ) - 1) :=
  var_dim_noInt_le_printed (n := 2) (K := 1) one_pos (by norm_num) _ _ (M := 1)
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => ⟨by norm_num, by norm_num⟩) (by norm_num)

/-- `var_dim_noInt_le_of_half` on [two units, one treated](goal). -/
theorem var_dim_noInt_le_of_half_witness :
    (completeRandomization (V := Fin 2) 1 (by simp)).Var
        (estimate (crdAssign 1) (dimObs 1) (noIntSched (fun _ => 1 / 4) (fun _ => 3 / 4)))
      ≤ 1 ^ 2 / (((2 : ℕ) : ℝ) - 1) :=
  var_dim_noInt_le_of_half (n := 2) (K := 1) one_pos rfl _ _ (M := 1)
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => ⟨by norm_num, by norm_num⟩)

/-- `N_A = ⌊N/2⌋` is [eventually balanced with `c = 1/4`](goal). -/
lemma half_balanced :
    ∀ᶠ n : ℕ in atTop,
      (1 / 4 : ℝ) * n ≤ ((n / 2 : ℕ) : ℝ) ∧ ((n / 2 : ℕ) : ℝ) ≤ (1 - 1 / 4) * n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have h2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor <;> linarith

/-- `var_diffInMeans_isBigO` (hence `var_diffInMeans_le_of_balanced`) for [`N_A = ⌊N/2⌋`,
`c = 1/4`, treated outcomes `1` on the first unit and `0` elsewhere, control outcomes
`0`](goal). -/
theorem var_diffInMeans_isBigO_witness :
    (fun n => (completeRandomization (V := Fin n) (n / 2) (by simpa using Nat.div_le_self n 2)).Var
        (diffInMeans (n / 2) (fun i => if (i : ℕ) = 0 then 1 else 0) (fun _ => 0)))
      =O[atTop] (fun n : ℕ => (1 : ℝ) / n) :=
  var_diffInMeans_isBigO (K := fun n => n / 2) (fun n => Nat.div_le_self n 2)
    (by norm_num : (0 : ℝ) < 1 / 4) half_balanced _ _ (lo := 0) (hi := 1)
    (fun _ i => by split_ifs <;> norm_num) (fun _ _ => by norm_num)

/-- `var_dim_printed_bound_fails` and `var_dim_rate_fails_unbalanced` at [`M = 1`, `N = 28`](goal).
-/
theorem var_dim_counterexamples_witness :
    4 * 1 ^ 2 / (((2 * 14 : ℕ) : ℝ) - 1) <
        (completeRandomization (V := Fin (2 * 14)) 1 (by simp)).Var
          (estimate (crdAssign 1) (dimObs 1)
            (noIntSched (halves 14 (1 / 10) (9 * 1 / 10)) (fun _ => 1 / 2))) ∧
      ¬ (fun m : ℕ => (completeRandomization (V := Fin (2 * (m + 1))) 1
            (by rw [Fintype.card_fin]; omega)).Var
          (estimate (crdAssign 1) (dimObs 1)
            (noIntSched (halves (m + 1) (1 / 4) (3 * 1 / 4)) (fun _ => 1 / 2))))
        =O[atTop] (fun m : ℕ => 1 / ((2 * (m + 1) : ℕ) : ℝ)) :=
  ⟨(var_dim_printed_bound_fails one_pos 14 le_rfl).2.2,
    (var_dim_rate_fails_unbalanced one_pos).2.2⟩

end Witnesses

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
alias table2_effective_sparse := tendsto_E_card_effTreat_sparse
@[deprecated (since := "2026-12-13")] alias table2_effective_dense := tendsto_E_card_effTreat_dense
@[deprecated (since := "2026-12-13")] alias table2_fraction_sparse := tendsto_E_infoSet_frac_sparse
@[deprecated (since := "2026-12-13")] alias table2_fraction_dense := tendsto_E_infoSet_frac_dense
@[deprecated (since := "2026-12-13")] alias section22_var_le := var_dim_noInt_le
@[deprecated (since := "2026-12-13")] alias section22_bound_eq := var_dim_bound_eq
@[deprecated (since := "2026-12-13")] alias section22_printed_bound := var_dim_noInt_le_printed
@[deprecated (since := "2026-12-13")] alias section22_balanced := var_dim_noInt_le_of_half
@[deprecated (since := "2026-12-13")]
alias section22_printed_bound_false := var_dim_printed_bound_fails
@[deprecated (since := "2026-12-13")]
alias section22_rate_needs_balance := var_dim_rate_fails_unbalanced
@[deprecated (since := "2026-12-13")]
alias table2_effective_sparse_witness := tendsto_E_card_effTreat_sparse_witness
@[deprecated (since := "2026-12-13")]
alias table2_effective_dense_witness := tendsto_E_card_effTreat_dense_witness
@[deprecated (since := "2026-12-13")]
alias table2_fraction_sparse_witness := tendsto_E_infoSet_frac_sparse_witness
@[deprecated (since := "2026-12-13")]
alias table2_fraction_dense_witness := tendsto_E_infoSet_frac_dense_witness
@[deprecated (since := "2026-12-13")] alias section22_var_le_witness := var_dim_noInt_le_witness
@[deprecated (since := "2026-12-13")]
alias section22_printed_bound_witness := var_dim_noInt_le_printed_witness
@[deprecated (since := "2026-12-13")]
alias section22_balanced_witness := var_dim_noInt_le_of_half_witness
@[deprecated (since := "2026-12-13")]
alias section22_counterexamples_witness := var_dim_counterexamples_witness

end ExperimentLib
