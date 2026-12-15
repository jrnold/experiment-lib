/-
M41b: the gap between the difference in means and Horvitz–Thompson vanishes as the largest
cluster's share of the population vanishes (`docs/notes/eku-holtz-proof-check.md` §1a,
finding 1).

Holtz et al. (2025) state Proposition 1 for the difference in means but prove it for
`E[τ̂_HT]`; the note shows the gap between the two is a finite-sample ratio bias. This file
proves when that gap vanishes, for any bounded outcomes, with or without interference.

**The leading term is `O(√H)`.** For statistics `u`, `v` with `0 ≤ v ≤ M` and `|u| ≤ Y v`,
the Hartley–Ross leading term `L = (R Var v − Cov(u, v))/(E v)² = −Cov(u − R v, v)/(E v)²`
(`ratioLead_eq_neg_cov`) satisfies `|L| ≤ 2Y M √Var v/(E v)²` by Cauchy–Schwarz
(`abs_ratioLead_le`). For the arms of the difference in means, with `H = ∑ₖ nₖ²/n²`
(`shareH`), this gives `|L₁ − L₀| ≤ 2Y √(p(1 − p)) (1/p² + 1/(1 − p)²) √H`
(`abs_hajekLeadGen_le`). With interference `√H` cannot be improved to `H`: if every unit's
outcome is the sign of `B₁ − pn` (singleton clusters, so `H = 1/n`), the difference in means is
`0` and `E τ̂_HT` is of order `1/√n` (Python, `tests/test_exact_hajek_gap.py`).

**The gap.** Hence, with `q = (1 − p)^{K'} + p^{K'}` and `K'` the number of nonempty clusters
(`abs_dim_sub_ht_le`):

  `|E[DIM | both arms] − E τ̂_HT| ≤ 2Y √(p(1 − p)) (1/p² + 1/(1 − p)²) √H
      + 2Y((1 − p)/p + p/(1 − p)) H + Y q + 2Y q/(1 − q)`.

By Cauchy–Schwarz `K' H ≥ 1` (`one_le_card_image_mul_shareH`), so `H → 0` forces `K' → ∞` and
`q → 0`: **if `H → 0` the gap tends to `0`** (`tendsto_dim_sub_ht`). Since
`(max share)² ≤ H ≤ max share`, `H → 0` is the same as the largest cluster's share of the
population tending to `0`; the direction used here is `tendsto_dim_sub_ht_of_maxShare`, and
clusters of bounded size with `K' → ∞` are a special case (`tendsto_dim_sub_ht_of_bounded`).
Singleton clusters on `Fin (k + 1)` satisfy the hypotheses for any bounded outcomes, with any
interference (`tendsto_dim_sub_ht_singletons`).

**`K' → ∞` alone is not enough.** One cluster of `N` units with outcome `1` plus `N` singleton
clusters with outcome `0` (`giantClus`, `giantY`), no interference and no effect, so the
average effect and `E τ̂_HT` are `0`. `E[DIM | both arms] ≤ (3p − 1)/2 + (1 − p)^{N+1}/2`
whenever the right side is `≤ 0` (`giant_gap_le`); at `p = 1/4` that is at most `−1/16` for
`N ≥ 7`. So for every `p < 1/3` the gap does not tend to `0` although `K' = N + 1 → ∞`; here
`H ≥ 1/4` (`giant_counterexample`). Exactly, the gap tends to `p/(1 + p) − (1 − p)/(2 − p)`,
`−8/35` at `p = 1/4`, which is nonzero for every `p ≠ 1/2` (Python,
`tests/test_exact_hajek_gap.py`).
-/
module

public import ExperimentLib.Results.Hajek.HajekRatio
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE abs_E_le_E)

namespace ExperimentLib

/-! ### The leading term by Cauchy–Schwarz -/

section Lead

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- [The leading term is a covariance](goal): `L = −Cov(u − R v, v)/(E v)²` with
`R = E u/E v`, for [statistics `u`, `v`](hyp:u,v) of [a design](hyp:D). -/
lemma ratioLead_eq_neg_cov (u v : Ω → ℝ) :
    ratioLead D u v = -D.Cov (fun z => u z - D.E u / D.E v * v z) v / D.E v ^ 2 := by
  unfold ratioLead
  rw [FiniteDesign.Cov_sub_left, FiniteDesign.Cov_const_mul_left, FiniteDesign.Cov_self]
  ring

/-- **The leading term is at most `2Y M √Var v/(E v)²`.** For [`0 ≤ v ≤ M`](hyp:hv0,hvM),
[`|u| ≤ Y v`](hyp:hu) and [`E v > 0`](hyp:hEv), [`|L| ≤ 2Y M √Var v/(E v)²`](goal):
`|u − R v| ≤ 2Y v ≤ 2Y M`, then Cauchy–Schwarz. -/
theorem abs_ratioLead_le (u v : Ω → ℝ) (Y M : ℝ) (hY0 : 0 ≤ Y) (hv0 : ∀ z, 0 ≤ v z)
    (hvM : ∀ z, v z ≤ M) (hu : ∀ z, |u z| ≤ Y * v z) (hEv : 0 < D.E v) :
    |ratioLead D u v| ≤ 2 * Y * M * Real.sqrt (D.Var v) / D.E v ^ 2 := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hR : |D.E u / D.E v| ≤ Y := abs_div_le_of_abs_le_mul hY0 hEv.le
    ((abs_E_le_E D hu).trans (le_of_eq (FiniteDesign.E_const_mul ..)))
  obtain ⟨z₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hEv.ne'
  have hM : 0 ≤ 2 * Y * M := by
    have := (hv0 z₀).trans (hvM z₀)
    positivity
  have hwb : ∀ z, |u z - D.E u / D.E v * v z| ≤ 2 * Y * M := fun z => by
    have h1 : |u z - D.E u / D.E v * v z| ≤ |u z| + |D.E u / D.E v| * v z := by
      calc _ ≤ |u z| + |D.E u / D.E v * v z| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_of_nonneg (hv0 z)]
    have h2 : |D.E u / D.E v| * v z ≤ Y * v z := mul_le_mul_of_nonneg_right hR (hv0 z)
    have h3 : Y * v z ≤ Y * M := mul_le_mul_of_nonneg_left (hvM z) hY0
    linarith [hu z]
  have hVw : D.Var (fun z => u z - D.E u / D.E v * v z) ≤ (2 * Y * M) ^ 2 := by
    rw [FiniteDesign.Var_eq]
    have : D.E (fun z => (u z - D.E u / D.E v * v z) ^ 2) ≤ (2 * Y * M) ^ 2 := by
      refine (FiniteDesign.E_mono D (Y := fun _ => (2 * Y * M) ^ 2) fun z => ?_).trans
        (le_of_eq (FiniteDesign.E_const ..))
      exact sq_le_sq' (abs_le.mp (hwb z)).1 (abs_le.mp (hwb z)).2
    nlinarith [sq_nonneg (D.E (fun z => u z - D.E u / D.E v * v z))]
  have hsw : Real.sqrt (D.Var (fun z => u z - D.E u / D.E v * v z)) ≤ 2 * Y * M :=
    (Real.sqrt_le_sqrt hVw).trans (le_of_eq (Real.sqrt_sq hM))
  have hcov := D.abs_Cov_le (fun z => u z - D.E u / D.E v * v z) v
  rw [ratioLead_eq_neg_cov, abs_div, abs_neg, abs_of_pos (pow_pos hEv 2)]
  exact div_le_div_of_nonneg_right
    (hcov.trans (mul_le_mul_of_nonneg_right hsw (Real.sqrt_nonneg _))) (pow_pos hEv 2).le

end Lead

/-! ### The arms -/

section Arms

variable {U C : Type*} [Fintype U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [Fintype C] [DecidableEq C] in
/-- [`B₁ ≤ n`](goal) at [every assignment](hyp:z). -/
lemma armCnt1_le (z : C → Bool) : armCnt1 clus z ≤ Fintype.card U := by
  unfold armCnt1
  calc ∑ i, unitTreatInd clus i z ≤ ∑ _i : U, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by rcases unitTreatInd_cases clus i z with h | h <;> simp [h]
    _ = Fintype.card U := by simp

omit [Fintype C] [DecidableEq C] in
/-- [`B₀ ≤ n`](goal) at [every assignment](hyp:z). -/
lemma armCnt0_le (z : C → Bool) : armCnt0 clus z ≤ Fintype.card U := by
  unfold armCnt0
  calc ∑ i, (1 - unitTreatInd clus i z) ≤ ∑ _i : U, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by rcases unitTreatInd_cases clus i z with h | h <;> simp [h]
    _ = Fintype.card U := by simp

/-- [`2Y n √(c S)/(a n)² = 2Y √c/a² · √(S/n²)`](goal) for [`c, S ≥ 0` and `n, a >
0`](hyp:hc,hS,hn,ha), the arithmetic shared by both arms. -/
lemma arm_bound_eq (Y c a S n : ℝ) (hc : 0 ≤ c) (hS : 0 ≤ S) (hn : 0 < n) (ha : 0 < a) :
    2 * Y * n * Real.sqrt (c * S) / (a * n) ^ 2
      = 2 * Y * Real.sqrt c / a ^ 2 * Real.sqrt (S / n ^ 2) := by
  rw [Real.sqrt_mul hc, Real.sqrt_div hS, Real.sqrt_sq hn.le]
  field_simp

/-- **Treated arm.** For [outcomes bounded by `Y`](hyp:hY), with or without interference, and
[a nonempty population](hyp:hU), [`|L₁| ≤ 2Y √(p(1 − p))/p² · √H`](goal). -/
theorem abs_lead_treated_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U) :
    |ratioLead (design (C := C) p hp0.le hp1.le) (armTot1 clus μ) (armCnt1 clus)|
      ≤ 2 * Y * Real.sqrt (p * (1 - p)) / p ^ 2 * Real.sqrt (shareH clus) := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have hE := E_armCnt1 clus p hp0 hp1
  have hEpos : 0 < (design (C := C) p hp0.le hp1.le).E (armCnt1 clus) := by rw [hE]; positivity
  refine (abs_ratioLead_le _ _ _ Y _ hY0 (armCnt1_nonneg clus) (armCnt1_le clus)
    (abs_armTot1_le clus μ Y hY) hEpos).trans (le_of_eq ?_)
  rw [var_armCnt1 clus p hp0 hp1, hE]
  unfold shareH
  exact arm_bound_eq Y _ p _ _ (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn hp0

/-- **Control arm.** As `abs_lead_treated_le`, [`|L₀| ≤ 2Y √(p(1 − p))/(1 − p)² ·
√H`](goal). -/
theorem abs_lead_control_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U) :
    |ratioLead (design (C := C) p hp0.le hp1.le) (armTot0 clus μ) (armCnt0 clus)|
      ≤ 2 * Y * Real.sqrt (p * (1 - p)) / (1 - p) ^ 2 * Real.sqrt (shareH clus) := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have h1p : 0 < 1 - p := by linarith
  have hE := E_armCnt0 clus p hp0 hp1
  have hEpos : 0 < (design (C := C) p hp0.le hp1.le).E (armCnt0 clus) := by rw [hE]; positivity
  refine (abs_ratioLead_le _ _ _ Y _ hY0 (armCnt0_nonneg clus) (armCnt0_le clus)
    (abs_armTot0_le clus μ Y hY) hEpos).trans (le_of_eq ?_)
  rw [var_armCnt0 clus p hp0 hp1, hE]
  unfold shareH
  exact arm_bound_eq Y _ (1 - p) _ _ (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn
    h1p

/-- **The leading term of the gap is `O(√H)`.** For [outcomes bounded by `Y`](hyp:hY), with or
without interference, and [a nonempty population](hyp:hU),
[`|L₁ − L₀| ≤ 2Y √(p(1 − p)) (1/p² + 1/(1 − p)²) √H`](goal). -/
theorem abs_hajekLeadGen_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U) :
    |hajekLeadGen clus μ p hp0 hp1|
      ≤ 2 * Y * Real.sqrt (p * (1 - p)) * (1 / p ^ 2 + 1 / (1 - p) ^ 2)
        * Real.sqrt (shareH clus) := by
  have h1 := abs_lead_treated_le clus μ p hp0 hp1 Y hY0 hY hU
  have h0 := abs_lead_control_le clus μ p hp0 hp1 Y hY0 hY hU
  unfold hajekLeadGen
  refine (abs_sub _ _).trans ((add_le_add h1 h0).trans (le_of_eq ?_))
  ring

end Arms

/-! ### The gap -/

section Gap

variable {U C : Type*} [Fintype U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- The [bound on the gap](goal) between `E[DIM | both arms]` and `E τ̂_HT`, as a function of
[the treatment probability `p`](hyp:p), [the outcome bound `Y`](hyp:Y), [the Herfindahl index
`H`](hyp:H) and [the number of nonempty clusters `K'`](hyp:K):
`2Y √(p(1 − p)) (1/p² + 1/(1 − p)²) √H + 2Y((1 − p)/p + p/(1 − p)) H + Y q + 2Y q/(1 − q)`
with `q = (1 − p)^{K'} + p^{K'}`. -/
noncomputable def gapBound (p Y H : ℝ) (K : ℕ) : ℝ :=
  2 * Y * Real.sqrt (p * (1 - p)) * (1 / p ^ 2 + 1 / (1 - p) ^ 2) * Real.sqrt H
    + 2 * Y * ((1 - p) / p + p / (1 - p)) * H
    + Y * ((1 - p) ^ K + p ^ K) + 2 * Y * ((1 - p) ^ K + p ^ K) / (1 - ((1 - p) ^ K + p ^ K))

/-- The [gap](goal) `E[DIM | both arms nonempty] − E τ̂_HT` under Bernoulli(`p`) cluster
randomization, for [a clustering](hyp:clus), [potential outcomes](hyp:μ) and [a treatment
probability `p ∈ (0, 1)`](hyp:p,hp0,hp1). -/
noncomputable def dimHtGap : ℝ :=
  condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus μ)
    - (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ)

/-- **The gap between the difference in means and Horvitz–Thompson.** Under Bernoulli(`p`)
cluster randomization with [outcomes bounded by `Y`](hyp:hY), with or without interference,
[a nonempty population](hyp:hU) and [`q = (1 − p)^{K'} + p^{K'} < 1`](hyp:hq),
[`|E[DIM | both arms nonempty] − E τ̂_HT| ≤ gapBound p Y H K'`](goal). -/
theorem abs_dim_sub_ht_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus μ)
        - (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ)|
      ≤ gapBound p Y (shareH clus) (univ.image clus).card := by
  have hb := hajek_dim_bias clus μ p hp0 hp1 Y hY0 hY hU hq
  have hL := abs_hajekLeadGen_le clus μ p hp0 hp1 Y hY0 hY hU
  unfold gapBound
  calc _ = |(condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus μ)
          - (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ)
          - hajekLeadGen clus μ p hp0 hp1) + hajekLeadGen clus μ p hp0 hp1| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **`K' H ≥ 1`** (Cauchy–Schwarz, `n² = (∑ₖ nₖ)² ≤ K' ∑ₖ nₖ²`): for [a nonempty
population](hyp:hU), [the number of nonempty clusters times `H` is at least `1`](goal). So
`H ≥ 1/K'`, and `H → 0` forces `K' → ∞`. -/
lemma one_le_card_image_mul_shareH (hU : 0 < Fintype.card U) :
    1 ≤ ((univ.image clus).card : ℝ) * shareH clus := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have hsum : (Fintype.card U : ℝ) = ∑ c ∈ univ.image clus, (clusterSize clus c : ℝ) := by
    have := Finset.card_eq_sum_card_image clus (univ : Finset U)
    rw [Finset.card_univ] at this
    rw [this]
    push_cast
    rfl
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ.image clus)
    (f := fun c => (clusterSize clus c : ℝ))
  have hsub : ∑ c ∈ univ.image clus, (clusterSize clus c : ℝ) ^ 2
      ≤ ∑ c, (clusterSize clus c : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hK : (0 : ℝ) ≤ (univ.image clus).card := Nat.cast_nonneg _
  unfold shareH
  rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul, hsum]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsub hK)

end Gap

/-! ### Limits along a sequence of experiments -/

section Limits

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

include hp0 hp1 in
/-- [`q = (1 − p)^{K'} + p^{K'} → 0`](goal) when [`K' → ∞`](hyp:hK). -/
lemma tendsto_q {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    Tendsto (fun k => (1 - p) ^ K k + p ^ K k) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - p)
    (by linarith : 1 - p < 1)).comp hK
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).comp hK
  simpa using h1.add h2

include hp0 hp1 in
/-- [`gapBound p Y H K' → 0`](goal) when [`H → 0`](hyp:hH) and [`K' → ∞`](hyp:hK). -/
lemma tendsto_gapBound (Y : ℝ) {H : ℕ → ℝ} {K : ℕ → ℕ} (hH : Tendsto H atTop (𝓝 0))
    (hK : Tendsto K atTop atTop) :
    Tendsto (fun k => gapBound p Y (H k) (K k)) atTop (𝓝 0) := by
  have hq := tendsto_q p hp0 hp1 hK
  have hs : Tendsto (fun k => Real.sqrt (H k)) atTop (𝓝 0) := by simpa using hH.sqrt
  have h := (((tendsto_const_nhds (x := 2 * Y * Real.sqrt (p * (1 - p))
      * (1 / p ^ 2 + 1 / (1 - p) ^ 2))).mul hs).add
    ((tendsto_const_nhds (x := 2 * Y * ((1 - p) / p + p / (1 - p)))).mul hH)).add
    ((tendsto_const_nhds (x := Y)).mul hq) |>.add
    (((tendsto_const_nhds (x := 2 * Y)).mul hq).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hq) (by norm_num))
  unfold gapBound
  simpa using h

variable {U C : ℕ → Type*} [∀ k, Fintype (U k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable (clus : ∀ k, U k → C k) (μ : ∀ k, U k → (U k → Bool) → ℝ)

/-- **`H → 0` forces `K' → ∞`.** For [nonempty populations](hyp:hU) with [`H → 0`](hyp:hH),
[the number of nonempty clusters tends to infinity](goal). -/
lemma tendsto_card_image_of_shareH (hU : ∀ k, 0 < Fintype.card (U k))
    (hH : Tendsto (fun k => shareH (clus k)) atTop (𝓝 0)) :
    Tendsto (fun k => (univ.image (clus k)).card) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hb : (0 : ℝ) < 1 / ((b : ℝ) + 1) := by positivity
  filter_upwards [hH.eventually (gt_mem_nhds hb)] with k hk
  have h1 := one_le_card_image_mul_shareH (clus k) (hU k)
  have hK : (0 : ℝ) ≤ (univ.image (clus k)).card := Nat.cast_nonneg _
  have h2 : (1 : ℝ) ≤ (univ.image (clus k)).card / ((b : ℝ) + 1) := by
    calc (1 : ℝ) ≤ (univ.image (clus k)).card * shareH (clus k) := h1
      _ ≤ (univ.image (clus k)).card * (1 / ((b : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hk.le hK
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)] at h2
  exact_mod_cast (by linarith : (b : ℝ) ≤ (univ.image (clus k)).card)

/-- **The gap vanishes when `H → 0`.** Along [a sequence of Bernoulli(`p`) cluster-randomized
experiments](hyp:clus) with [nonempty populations](hyp:hU), [potential outcomes bounded by a
common `Y`](hyp:hY) (interference allowed) and [Herfindahl index `H = ∑ₖ nₖ²/n² → 0`](hyp:hH),
[`E[DIM | both arms nonempty] − E τ̂_HT → 0`](goal). -/
theorem tendsto_dim_sub_ht (Y : ℝ) (hY : ∀ k i d, |μ k i d| ≤ Y)
    (hU : ∀ k, 0 < Fintype.card (U k)) (hH : Tendsto (fun k => shareH (clus k)) atTop (𝓝 0)) :
    Tendsto (fun k => dimHtGap (clus k) (μ k) p hp0 hp1) atTop (𝓝 0) := by
  have hY0 : 0 ≤ Y := by
    obtain ⟨i⟩ : Nonempty (U 0) := Fintype.card_pos_iff.mp (hU 0)
    exact (abs_nonneg _).trans (hY 0 i (fun _ => true))
  have hK := tendsto_card_image_of_shareH clus hU hH
  have hq := tendsto_q p hp0 hp1 hK
  have hb := tendsto_gapBound p hp0 hp1 Y hH hK
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hq.eventually (gt_mem_nhds one_pos)] with k hk
  rw [Real.norm_eq_abs]
  exact abs_dim_sub_ht_le (clus k) (μ k) p hp0 hp1 Y hY0 (hY k) (hU k) hk

/-- [`H ≥ 0`](goal) for [each clustering of the sequence](hyp:clus). -/
lemma shareH_nonneg_seq (k : ℕ) : 0 ≤ shareH (clus k) :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- **The largest cluster's share.** If [every cluster of the `k`-th experiment has at most
`sₖ` units](hyp:hs) and [`sₖ/nₖ → 0`](hyp:hshare), then (with [nonempty
populations](hyp:hU) and [outcomes bounded by `Y`](hyp:hY))
[`E[DIM | both arms nonempty] − E τ̂_HT → 0`](goal), since `H ≤ sₖ/nₖ`. -/
theorem tendsto_dim_sub_ht_of_maxShare (Y : ℝ) (hY : ∀ k i d, |μ k i d| ≤ Y)
    (hU : ∀ k, 0 < Fintype.card (U k)) (s : ℕ → ℕ)
    (hs : ∀ k i, clusterSize (clus k) (clus k i) ≤ s k)
    (hshare : Tendsto (fun k => (s k : ℝ) / Fintype.card (U k)) atTop (𝓝 0)) :
    Tendsto (fun k => dimHtGap (clus k) (μ k) p hp0 hp1) atTop (𝓝 0) :=
  tendsto_dim_sub_ht p hp0 hp1 clus μ Y hY hU
    (squeeze_zero (shareH_nonneg_seq clus) (fun k => shareH_le (clus k) (s k) (hs k) (hU k)) hshare)

/-- **Bounded cluster sizes.** If [every cluster has at most `s` units](hyp:hs) and [the number
of nonempty clusters `K' → ∞`](hyp:hK), then (with [nonempty populations](hyp:hU) and
[outcomes bounded by `Y`](hyp:hY)) [`E[DIM | both arms nonempty] − E τ̂_HT → 0`](goal), since
`H ≤ s/n ≤ s/K'`. -/
theorem tendsto_dim_sub_ht_of_bounded (Y : ℝ) (hY : ∀ k i d, |μ k i d| ≤ Y)
    (hU : ∀ k, 0 < Fintype.card (U k)) (s : ℕ)
    (hs : ∀ k i, clusterSize (clus k) (clus k i) ≤ s)
    (hK : Tendsto (fun k => (univ.image (clus k)).card) atTop atTop) :
    Tendsto (fun k => dimHtGap (clus k) (μ k) p hp0 hp1) atTop (𝓝 0) := by
  refine tendsto_dim_sub_ht_of_maxShare p hp0 hp1 clus μ Y hY hU (fun _ => s) hs ?_
  refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun k => ?_) ((tendsto_const_div_atTop_nhds_zero_nat (s : ℝ)).comp hK)
  have hn : (0 : ℝ) < Fintype.card (U k) := by exact_mod_cast hU k
  have hK0 : 0 < (univ.image (clus k)).card := by
    obtain ⟨i⟩ : Nonempty (U k) := Fintype.card_pos_iff.mp (hU k)
    exact Finset.card_pos.mpr ⟨clus k i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hKn : ((univ.image (clus k)).card : ℝ) ≤ Fintype.card (U k) := by
    exact_mod_cast (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hK0) hKn

end Limits

/-! ### Witness: singleton clusters -/

section Singletons

/-- [Singleton clusters on `n = k + 1` units have `H = 1/(k + 1)`](goal). -/
lemma shareH_singletons (k : ℕ) :
    shareH (id : Fin (k + 1) → Fin (k + 1)) = 1 / ((k : ℝ) + 1) := by
  have hs : ∀ c : Fin (k + 1), clusterSize (id : Fin (k + 1) → Fin (k + 1)) c = 1 := fun c => by
    simp [clusterSize, Finset.filter_eq']
  unfold shareH
  simp only [hs, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- **The hypotheses are satisfiable.** With [a treatment probability `p ∈ (0, 1)`](hyp:p,hp0,hp1),
singleton clusters on `k + 1` units and [any potential outcomes bounded by `Y`](hyp:hY), with
any interference, [`E[DIM | both arms nonempty] − E τ̂_HT → 0`](goal). -/
theorem tendsto_dim_sub_ht_singletons (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : ∀ k, Fin (k + 1) → (Fin (k + 1) → Bool) → ℝ) (Y : ℝ) (hY : ∀ k i d, |μ k i d| ≤ Y) :
    Tendsto (fun k => dimHtGap (id : Fin (k + 1) → Fin (k + 1)) (μ k) p hp0 hp1) atTop (𝓝 0) :=
  tendsto_dim_sub_ht (U := fun k => Fin (k + 1)) (C := fun k => Fin (k + 1)) p hp0 hp1
    (fun _ => id) μ Y hY (fun k => by simp)
    (by simpa only [shareH_singletons] using tendsto_one_div_add_atTop_nhds_zero_nat)

end Singletons

/-! ### Counterexample: `K' → ∞` without `H → 0` -/

section Giant

/-- The [giant-cluster clustering](goal) of `2N` units: the `N` units `inl a` form one cluster
`none`, and each unit `inr j` is its own cluster `some j`. Its `K' = N + 1` nonempty clusters
grow, but `H ≥ 1/4`. -/
def giantClus (N : ℕ) : Fin N ⊕ Fin N → Option (Fin N) := Sum.elim (fun _ => none) some

/-- The [outcome](goal) `1` on the giant cluster and `0` on the singletons, the same with and
without treatment. -/
def giantY (N : ℕ) : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- [Every cluster of `giantClus N` is nonempty](goal) when [`N > 0`](hyp:hN), so `K' = N + 1`. -/
lemma giant_card_image (N : ℕ) (hN : 0 < N) : (univ.image (giantClus N)).card = N + 1 := by
  have hs : Function.Surjective (giantClus N) := fun c => by
    cases c with
    | none => exact ⟨Sum.inl ⟨0, hN⟩, rfl⟩
    | some j => exact ⟨Sum.inr j, rfl⟩
  rw [Finset.image_univ_of_surjective hs, Finset.card_univ, Fintype.card_option, Fintype.card_fin]

/-- [The giant cluster has `N` units](goal), for [any `N`](hyp:N). -/
lemma giant_clusterSize_none (N : ℕ) : clusterSize (giantClus N) none = N := by
  unfold clusterSize
  rw [Finset.card_filter, Fintype.sum_sum_type]
  simp [giantClus]

/-- [`H ≥ 1/4`](goal) for the giant-cluster clustering with [`N > 0`](hyp:hN): the giant cluster
holds half of the units. -/
lemma giant_shareH_ge (N : ℕ) (hN : 0 < N) : 1 / 4 ≤ shareH (giantClus N) := by
  have hn : (Fintype.card (Fin N ⊕ Fin N) : ℝ) = 2 * N := by simp; ring
  have h1 : (N : ℝ) ^ 2 ≤ ∑ c, (clusterSize (giantClus N) c : ℝ) ^ 2 := by
    have := Finset.single_le_sum (f := fun c => (clusterSize (giantClus N) c : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ none)
    simpa [giant_clusterSize_none] using this
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold shareH
  rw [hn, le_div_iff₀ (by positivity)]
  nlinarith

/-- [The giant-cluster outcome does not depend on the assignment](goal), for [any unit](hyp:i)
and [assignment](hyp:d). -/
lemma giant_mu (N : ℕ) (i : Fin N ⊕ Fin N) (d : Fin N ⊕ Fin N → Bool) :
    noInterference (giantY N) (giantY N) i d = giantY N i := by
  simp [noInterference]

/-- **The pointwise bound.** With [`N > 0`](hyp:hN), at [every assignment](hyp:z),
[`dim ≤ D − (1 − D)/2 + T₀/2`](goal), where `D` is the giant cluster's treatment and `T₀` is one
when every cluster is in control: `dim ≤ 1` when the giant cluster is treated, `dim = 0` when no
unit is, and otherwise the treated mean is `0` and the control mean is at least `1/2`. -/
lemma giant_dim_le_pt (N : ℕ) (hN : 0 < N) (z : Option (Fin N) → Bool) :
    dim (giantClus N) (noInterference (giantY N) (giantY N)) z
      ≤ unitTreatInd (giantClus N) (Sum.inl ⟨0, hN⟩) z
        - 1 / 2 * (1 - unitTreatInd (giantClus N) (Sum.inl ⟨0, hN⟩) z) + 1 / 2 * T0 univ z := by
  have hμ0 : ∀ i d, 0 ≤ noInterference (giantY N) (giantY N) i d := fun i d => by
    rw [giant_mu]; cases i <;> simp [giantY]
  have hμb : ∀ i d, |noInterference (giantY N) (giantY N) i d| ≤ 1 := fun i d => by
    rw [giant_mu]; cases i <;> simp [giantY]
  have htm : treatedMean (giantClus N) (noInterference (giantY N) (giantY N)) z ≤ 1 :=
    (abs_le.mp (abs_treatedMean_le (giantClus N) (noInterference (giantY N) (giantY N)) 1
      zero_le_one hμb z)).2
  have hcm : 0 ≤ controlMean (giantClus N) (noInterference (giantY N) (giantY N)) z := by
    rw [controlMean_eq_div]
    exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (one_sub_unitTreatInd_nonneg _ i z) (hμ0 i _)) (armCnt0_nonneg _ z)
  have hD : unitTreatInd (giantClus N) (Sum.inl ⟨0, hN⟩) z = if z none then 1 else 0 := rfl
  by_cases hz : z none = true
  · have hT : T0 univ z = 0 := Finset.prod_eq_zero (Finset.mem_univ none) (by simp [hz])
    rw [hD, if_pos hz, hT]
    unfold dim
    split_ifs
    · linarith
    · norm_num
  · have hz' : z none = false := by simpa using hz
    rw [hD, if_neg hz]
    by_cases hall : ∀ c, z c = false
    · have hT : T0 univ z = 1 := Finset.prod_eq_one fun c _ => by simp [hall c]
      rw [hT]
      unfold dim
      rw [if_neg fun h => by obtain ⟨i, hi⟩ := h.1; simp [hall] at hi]
      norm_num
    · push Not at hall
      obtain ⟨c, hc⟩ := hall
      have hc' : z c = true := by simpa using hc
      have hT : T0 univ z = 0 := Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc'])
      rw [hT]
      obtain ⟨j, rfl⟩ : ∃ j, c = some j := by
        cases c with
        | none => exact absurd hc' (by simp [hz'])
        | some j => exact ⟨j, rfl⟩
      have hboth : BothArms (giantClus N) z := ⟨⟨Sum.inr j, hc'⟩, ⟨Sum.inl ⟨0, hN⟩, hz'⟩⟩
      have hA1 : armTot1 (giantClus N) (noInterference (giantY N) (giantY N)) z = 0 := by
        unfold armTot1
        rw [Fintype.sum_sum_type]
        simp only [giant_mu]
        simp [giantY, unitTreatInd, treatInd, giantClus, hz']
      have hA0 : armTot0 (giantClus N) (noInterference (giantY N) (giantY N)) z = N := by
        unfold armTot0
        rw [Fintype.sum_sum_type]
        simp only [giant_mu]
        simp [giantY, unitTreatInd, treatInd, giantClus, hz']
      have hB0 : 0 < armCnt0 (giantClus N) z :=
        sum_one_sub_unitTreatInd_pos (giantClus N) z ⟨Sum.inl ⟨0, hN⟩, hz'⟩
      have hB0le : armCnt0 (giantClus N) z ≤ 2 * N := by
        have := armCnt0_le (giantClus N) z
        simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at this
        linarith
      have hcm2 : 1 / 2 ≤ controlMean (giantClus N) (noInterference (giantY N) (giantY N)) z := by
        rw [controlMean_eq_div, hA0, le_div_iff₀ hB0]
        linarith
      unfold dim
      rw [if_pos hboth, treatedMean_eq_div, hA1, zero_div]
      linarith

/-- For the giant-cluster example with [`N > 0`](hyp:hN) under Bernoulli(`p`) cluster
randomization, [`p ∈ (0, 1)`](hyp:hp0,hp1), [`E[dim] ≤ (3p − 1)/2 + (1 − p)^{N+1}/2`](goal):
the expectation of the pointwise bound `giant_dim_le_pt`. -/
lemma giant_E_dim_le (N : ℕ) (hN : 0 < N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := Option (Fin N)) p hp0.le hp1.le).E
        (dim (giantClus N) (noInterference (giantY N) (giantY N)))
      ≤ (3 * p - 1) / 2 + 1 / 2 * (1 - p) ^ (N + 1) := by
  refine (FiniteDesign.E_mono _ (giant_dim_le_pt N hN)).trans (le_of_eq ?_)
  rw [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
    FiniteDesign.E_sub, FiniteDesign.E_const,
    E_unitTreatInd_design (giantClus N) p hp0 hp1, E_T0 p hp0.le hp1.le, Finset.card_univ,
    Fintype.card_option, Fintype.card_fin]
  ring

/-- [`(1 − p)^K + p^K < 1`](goal) for [`K ≥ 2`](hyp:hK) and [`p ∈ (0, 1)`](hyp:hp0,hp1). -/
lemma pow_add_pow_lt_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 2 ≤ K) :
    (1 - p) ^ K + p ^ K < 1 := by
  have h1 : (1 - p) ^ K ≤ (1 - p) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) hK
  have h2 : p ^ K ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1.le hK
  nlinarith [mul_pos hp0 (by linarith : (0 : ℝ) < 1 - p)]

/-- **The giant-cluster gap.** With [`p ∈ (0, 1)`](hyp:hp0,hp1), [`N > 0`](hyp:hN) and [`b =
(3p − 1)/2 + (1 − p)^{N+1}/2 ≤ 0`](hyp:hb), [`E[DIM | both arms nonempty] − E τ̂_HT ≤
b`](goal). The average effect and `E τ̂_HT` are `0`, so this is the difference in means' bias. -/
theorem giant_gap_le (N : ℕ) (hN : 0 < N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hb : (3 * p - 1) / 2 + 1 / 2 * (1 - p) ^ (N + 1) ≤ 0) :
    dimHtGap (giantClus N) (noInterference (giantY N) (giantY N)) p hp0 hp1
      ≤ (3 * p - 1) / 2 + 1 / 2 * (1 - p) ^ (N + 1) := by
  set D := design (C := Option (Fin N)) p hp0.le hp1.le
  have hU : 0 < Fintype.card (Fin N ⊕ Fin N) := by simp; omega
  have hHT : D.E (tauHat p (giantClus N) (noInterference (giantY N) (giantY N))) = 0 := by
    rw [E_tauHat_noInterference (giantClus N) (giantY N) (giantY N) p hp0 hp1 hU]
    simp [gate, noInterference]
  have hq := pr_not_bothArms_le (giantClus N) p hp0 hp1
  rw [giant_card_image N hN] at hq
  have hq1 := pow_add_pow_lt_one p hp0 hp1 (N + 1) (by omega)
  have hP : 0 < D.Pr (BothArms (giantClus N)) := by linarith
  have hP1 : D.Pr (BothArms (giantClus N)) ≤ 1 := D.Pr_le_one _
  have hE := giant_E_dim_le N hN p hp0 hp1
  unfold dimHtGap
  rw [hHT, sub_zero, condE_dim, div_le_iff₀ hP]
  nlinarith

/-- **`K' → ∞` is not enough.** For [`p ∈ (0, 1/3)`](hyp:hp0,hp3) (with [`p < 1`](hyp:hp1)),
along the giant-cluster examples [the number of nonempty clusters tends to infinity and
`H ≥ 1/4`, but `E[DIM | both arms nonempty] − E τ̂_HT` does not tend to `0`](goal): it is at
most `(3p − 1)/4 < 0` for all large `N`. -/
theorem giant_counterexample (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp3 : 3 * p < 1) :
    Tendsto (fun N => (univ.image (giantClus N)).card) atTop atTop
      ∧ (∀ N, 0 < N → 1 / 4 ≤ shareH (giantClus N))
      ∧ ¬ Tendsto (fun N => dimHtGap (giantClus N) (noInterference (giantY N) (giantY N)) p hp0 hp1)
          atTop (𝓝 0) := by
  refine ⟨tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b + 1, fun N hN => ?_⟩,
    giant_shareH_ge, fun h => ?_⟩
  · rw [giant_card_image N (by omega)]; omega
  have hpow : Tendsto (fun N : ℕ => (1 - p) ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - p)
      (by linarith : 1 - p < 1)).comp (tendsto_add_atTop_nat 1)
  have hε : (0 : ℝ) < (1 - 3 * p) / 2 := by linarith
  have hneg : (3 * p - 1) / 4 < (0 : ℝ) := by linarith
  obtain ⟨N, hN1, hNs, hNg⟩ := ((eventually_ge_atTop 1).and
    ((hpow.eventually (gt_mem_nhds hε)).and (h.eventually (lt_mem_nhds hneg)))).exists
  have hb : (3 * p - 1) / 2 + 1 / 2 * (1 - p) ^ (N + 1) ≤ (3 * p - 1) / 4 := by linarith
  have := giant_gap_le N (by omega) p hp0 hp1 (by linarith)
  linarith

end Giant

end ExperimentLib
