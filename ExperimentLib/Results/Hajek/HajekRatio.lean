/-
M23: the `O(1/K)` ratio bias of the Hájek difference in means under Bernoulli cluster
randomization (`docs/notes/hajek-ratio-bias.md`, `clustersel.hajek`).

**Second-order Hartley–Ross identity.** For statistics `u`, `v`, `r` of any finite design with
`r v = u` pointwise and `E v ≠ 0`, write `R = E u / E v`. Then
`E r = R + L + E[(r − R)(v − E v)²]/(E v)²` exactly, with the leading term
`L = (R Var v − Cov(u, v))/(E v)²` (`E_ratio_eq`). If `|r − R| ≤ c` pointwise the remainder is
at most `c Var v/(E v)²` (`abs_E_ratio_sub_lead_le`). Lean's `x / 0 = 0` makes `r = u/v` total,
and `r v = u` still holds where `v = 0` as long as `u = 0` there, so no event is excluded.

**Hájek under Bernoulli(`p`) cluster randomization.** The treated mean `A₁/B₁` and control mean
`A₀/B₀` are such ratios, with `E B₁ = pn`, `E B₀ = (1 − p)n` and
`Var B₁ = Var B₀ = p(1 − p) ∑ₖ nₖ²` (`var_armCnt1`, `var_armCnt0`), so the remainders are
`O(H)` with `H = ∑ₖ nₖ²/n²`. Moreover `E A₁/E B₁ − E A₀/E B₀ = E τ̂_HT` (`E_tauHat_eq_ratios`).
For any bounded outcomes, with or without interference (`hajek_dim_bias`):

  `|E[DIM | both arms] − E τ̂_HT − (L₁ − L₀)| ≤ 2Y((1 − p)/p + p/(1 − p)) H + Y q + 2Y q/(1 − q)`,

where `q = (1 − p)^{K'} + p^{K'}` bounds the probability of an empty arm (`K'` nonempty
clusters, `pr_not_bothArms_le`).

**No interference.** `L₁ − L₀` is `clustersel.hajek.hajek_bias_leading_term`,
`−(1/n²) ∑ₖ nₖ [(1 − p)/p (T₁ₖ − nₖ m₁) − p/(1 − p) (T₀ₖ − nₖ m₀)]` (`hajekLead`,
`lead_noInterference`), which is zero with equal cluster sizes (`hajekLead_eq_zero_of_card`)
and at most `2Y((1 − p)/p + p/(1 − p)) H` in absolute value. So the bias of the difference in
means for the average treatment effect is `O(H)`, and `H ≤ s/n ≤ s/K'` when every cluster has
at most `s` units (`hajek_dim_bias_noInterference`, `hajek_dim_bias_le_div_K`): the ratio bias
is `O(1/K)`.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Results.DiffInMeans
public import ExperimentLib.Results.CPM
public import ExperimentLib.Core.Exposure.ClusterIndicators
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (abs_E_le_E condE)

namespace ExperimentLib

/-! ### The second-order Hartley–Ross identity -/

section Ratio

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- The [leading term of the ratio bias](goal) `L = (R Var v − Cov(u, v))/(E v)²`, with
`R = E u/E v`, for [statistics `u`, `v`](hyp:u,v) of [a design](hyp:D). -/
noncomputable def ratioLead (u v : Ω → ℝ) : ℝ :=
  (D.E u / D.E v * D.Var v - D.Cov u v) / D.E v ^ 2

/-- **Second-order Hartley–Ross identity.** For [statistics `u`, `v`, `r` with `r v =
u`](hyp:hr) and [`E v ≠ 0`](hyp:hv), [`E r = E u/E v + L + E[(r − R)(v − E v)²]/(E v)²`](goal)
exactly, where `L = ratioLead D u v` and `R = E u/E v`. -/
theorem E_ratio_eq (u v r : Ω → ℝ) (hv : D.E v ≠ 0) (hr : ∀ z, r z * v z = u z) :
    D.E r = D.E u / D.E v + ratioLead D u v
      + D.E (fun z => (r z - D.E u / D.E v) * (v z - D.E v) ^ 2) / D.E v ^ 2 := by
  set d := D.E v with hd
  set R := D.E u / d with hR
  have hEu : D.E u = R * d := by rw [hR]; field_simp
  -- pointwise expansion of `r` around `R`
  have hpt : ∀ z, r z = R + (1 / d) * (u z - D.E u) + (-(R / d)) * (v z - d)
      + (-(1 / d ^ 2)) * ((u z - D.E u) * (v z - d)) + (R / d ^ 2) * ((v z - d) ^ 2)
      + (1 / d ^ 2) * ((r z - R) * (v z - d) ^ 2) := fun z => by
    rw [hEu, ← hr z]
    field_simp
    ring
  have e1 : D.E (fun z => u z - D.E u) = 0 := by
    rw [FiniteDesign.E_sub, FiniteDesign.E_const, sub_self]
  have e2 : D.E (fun z => v z - d) = 0 := by
    rw [FiniteDesign.E_sub, FiniteDesign.E_const, sub_self]
  rw [D.E_congr hpt]
  simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const, e1, e2]
  have hcov : D.E (fun z => (u z - D.E u) * (v z - d)) = D.Cov u v := rfl
  have hvar : D.E (fun z => (v z - d) ^ 2) = D.Var v := rfl
  rw [hcov, hvar]
  unfold ratioLead
  rw [← hd, ← hR]
  ring

/-- **The remainder is second order.** If [`|r − R| ≤ c` pointwise](hyp:hc), then
[`|E r − E u/E v − L| ≤ c Var v/(E v)²`](goal) (with [`r v = u`](hyp:hr), [`E v ≠
0`](hyp:hv)). -/
theorem abs_E_ratio_sub_lead_le (u v r : Ω → ℝ) (hv : D.E v ≠ 0) (hr : ∀ z, r z * v z = u z)
    (c : ℝ) (hc : ∀ z, |r z - D.E u / D.E v| ≤ c) :
    |D.E r - D.E u / D.E v - ratioLead D u v| ≤ c * D.Var v / D.E v ^ 2 := by
  rw [E_ratio_eq D u v r hv hr]
  have hd2 : 0 < D.E v ^ 2 := by positivity
  rw [show D.E u / D.E v + ratioLead D u v
        + D.E (fun z => (r z - D.E u / D.E v) * (v z - D.E v) ^ 2) / D.E v ^ 2
        - D.E u / D.E v - ratioLead D u v
      = D.E (fun z => (r z - D.E u / D.E v) * (v z - D.E v) ^ 2) / D.E v ^ 2 by ring,
    abs_div, abs_of_pos hd2]
  refine div_le_div_of_nonneg_right ?_ hd2.le
  -- `|E[f g²]| ≤ E[|f| g²] ≤ c E[g²]`
  have hb : ∀ z, (r z - D.E u / D.E v) * (v z - D.E v) ^ 2 ≤ c * (v z - D.E v) ^ 2 :=
    fun z => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hc z)) (sq_nonneg _)
  have hb' : ∀ z, -(c * (v z - D.E v) ^ 2) ≤ (r z - D.E u / D.E v) * (v z - D.E v) ^ 2 :=
    fun z => by
      have := mul_le_mul_of_nonneg_right ((neg_abs_le _).trans' (neg_le_neg (hc z)))
        (sq_nonneg (v z - D.E v))
      linarith
  have h1 := D.E_nonneg (X := fun z => c * (v z - D.E v) ^ 2
    - (r z - D.E u / D.E v) * (v z - D.E v) ^ 2) fun z => by linarith [hb z]
  have h2 := D.E_nonneg (X := fun z => (r z - D.E u / D.E v) * (v z - D.E v) ^ 2
    + c * (v z - D.E v) ^ 2) fun z => by linarith [hb' z]
  rw [FiniteDesign.E_sub, FiniteDesign.E_const_mul] at h1
  rw [FiniteDesign.E_add, FiniteDesign.E_const_mul] at h2
  have hvar : D.E (fun z => (v z - D.E v) ^ 2) = D.Var v := rfl
  rw [hvar] at h1 h2
  rw [abs_le]
  constructor <;> linarith

end Ratio

/-! ### The arms of the difference in means -/

section Arms

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (μ : U → (U → Bool) → ℝ)

/-- The [treated total](goal) `A₁ = ∑ᵢ Dᵢ Yᵢ` under [a clustering](hyp:clus), [potential
outcomes](hyp:μ) and [a cluster assignment](hyp:z). -/
noncomputable def armTot1 (z : C → Bool) : ℝ := ∑ i, unitTreatInd clus i z * μ i (lift clus z)

/-- The [number of treated units](goal) `B₁ = ∑ᵢ Dᵢ` under [a clustering](hyp:clus) and [a
cluster assignment](hyp:z). -/
noncomputable def armCnt1 (z : C → Bool) : ℝ := ∑ i, unitTreatInd clus i z

/-- The [control total](goal) `A₀ = ∑ᵢ (1 − Dᵢ) Yᵢ`. -/
noncomputable def armTot0 (z : C → Bool) : ℝ :=
  ∑ i, (1 - unitTreatInd clus i z) * μ i (lift clus z)

/-- The [number of control units](goal) `B₀ = ∑ᵢ (1 − Dᵢ)`. -/
noncomputable def armCnt0 (z : C → Bool) : ℝ := ∑ i, (1 - unitTreatInd clus i z)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma treatedMean_eq_div (z : C → Bool) :
    treatedMean clus μ z = armTot1 clus μ z / armCnt1 clus z := rfl

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma controlMean_eq_div (z : C → Bool) :
    controlMean clus μ z = armTot0 clus μ z / armCnt0 clus z := rfl

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma unitTreatInd_nonneg (i : U) (z : C → Bool) : 0 ≤ unitTreatInd clus i z := by
  rcases unitTreatInd_cases clus i z with h | h <;> simp [h]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma one_sub_unitTreatInd_nonneg (i : U) (z : C → Bool) : 0 ≤ 1 - unitTreatInd clus i z := by
  rcases unitTreatInd_cases clus i z with h | h <;> simp [h]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- `|A₁| ≤ Y B₁` for [outcomes bounded by `Y`](hyp:hY). -/
lemma abs_armTot1_le (Y : ℝ) (hY : ∀ i d, |μ i d| ≤ Y) (z : C → Bool) :
    |armTot1 clus μ z| ≤ Y * armCnt1 clus z := by
  unfold armTot1 armCnt1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (unitTreatInd_nonneg clus i z), mul_comm Y]
  exact mul_le_mul_of_nonneg_left (hY i _) (unitTreatInd_nonneg clus i z)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- `|A₀| ≤ Y B₀` for [outcomes bounded by `Y`](hyp:hY). -/
lemma abs_armTot0_le (Y : ℝ) (hY : ∀ i d, |μ i d| ≤ Y) (z : C → Bool) :
    |armTot0 clus μ z| ≤ Y * armCnt0 clus z := by
  unfold armTot0 armCnt0
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (one_sub_unitTreatInd_nonneg clus i z), mul_comm Y]
  exact mul_le_mul_of_nonneg_left (hY i _) (one_sub_unitTreatInd_nonneg clus i z)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma armCnt1_nonneg (z : C → Bool) : 0 ≤ armCnt1 clus z :=
  Finset.sum_nonneg fun i _ => unitTreatInd_nonneg clus i z

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma armCnt0_nonneg (z : C → Bool) : 0 ≤ armCnt0 clus z :=
  Finset.sum_nonneg fun i _ => one_sub_unitTreatInd_nonneg clus i z

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- A ratio of a total to a count bounded by `Y` times the count is bounded by `Y`. -/
lemma abs_div_le_of_abs_le_mul {a b Y : ℝ} (hY0 : 0 ≤ Y) (hb : 0 ≤ b) (h : |a| ≤ Y * b) :
    |a / b| ≤ Y := by
  rcases hb.lt_or_eq with hb | hb
  · rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; linarith
  · rw [← hb, div_zero, abs_zero]; exact hY0

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- The treated mean times the treated count is the treated total, also when no unit is
treated (`0 = 0`). -/
lemma treatedMean_mul_armCnt1 (z : C → Bool) :
    treatedMean clus μ z * armCnt1 clus z = armTot1 clus μ z := by
  rw [treatedMean_eq_div]
  by_cases h : armCnt1 clus z = 0
  · have h0 : ∀ i ∈ univ, unitTreatInd clus i z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => unitTreatInd_nonneg clus i z).mp h
    rw [h, mul_zero]
    unfold armTot1
    exact (Finset.sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]).symm
  · exact div_mul_cancel₀ _ h

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- The control mean times the control count is the control total. -/
lemma controlMean_mul_armCnt0 (z : C → Bool) :
    controlMean clus μ z * armCnt0 clus z = armTot0 clus μ z := by
  rw [controlMean_eq_div]
  by_cases h : armCnt0 clus z = 0
  · have h0 : ∀ i ∈ univ, 1 - unitTreatInd clus i z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => one_sub_unitTreatInd_nonneg clus i z).mp h
    rw [h, mul_zero]
    unfold armTot0
    exact (Finset.sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]).symm
  · exact div_mul_cancel₀ _ h

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma armCnt0_eq (z : C → Bool) : armCnt0 clus z = Fintype.card U - armCnt1 clus z := by
  unfold armCnt0 armCnt1
  rw [Finset.sum_sub_distrib]
  simp

end Arms

/-! ### Moments of the arm sizes under Bernoulli cluster randomization -/

section Moments

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] in
lemma E_armCnt1 : (design (C := C) p hp0.le hp1.le).E (armCnt1 clus) = p * Fintype.card U := by
  unfold armCnt1
  rw [FiniteDesign.E_sum]
  simp only [E_unitTreatInd_design clus p hp0 hp1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

omit [DecidableEq U] in
lemma E_armCnt0 :
    (design (C := C) p hp0.le hp1.le).E (armCnt0 clus) = (1 - p) * Fintype.card U := by
  rw [(design (C := C) p hp0.le hp1.le).E_congr (armCnt0_eq clus), FiniteDesign.E_sub,
    FiniteDesign.E_const, E_armCnt1 clus p hp0 hp1]
  ring

omit [Fintype U] [DecidableEq U] in
lemma cov_unitTreatInd (i k : U) :
    (design (C := C) p hp0.le hp1.le).Cov (unitTreatInd clus i) (unitTreatInd clus k)
      = if clus k = clus i then p * (1 - p) else 0 := by
  rw [FiniteDesign.Cov_eq, E_pair_design clus p hp0 hp1, E_unitTreatInd_design clus p hp0 hp1,
    E_unitTreatInd_design clus p hp0 hp1]
  split_ifs <;> ring

omit [DecidableEq U] in
/-- `Cov(∑ᵢ aᵢ Dᵢ, B₁) = p(1 − p) ∑ᵢ aᵢ n_{c(i)}`, for [unit weights `a`](hyp:a). -/
lemma cov_wsum_armCnt1 (a : U → ℝ) :
    (design (C := C) p hp0.le hp1.le).Cov (fun z => ∑ i, a i * unitTreatInd clus i z)
        (armCnt1 clus)
      = p * (1 - p) * ∑ i, a i * clusterSize clus (clus i) := by
  have e : armCnt1 clus = fun z => ∑ k ∈ univ, (1 : ℝ) * unitTreatInd clus k z := by
    funext z; simp [armCnt1]
  rw [e, FiniteDesign.Cov_linear_comb]
  simp only [mul_one, cov_unitTreatInd clus p hp0 hp1, mul_ite, mul_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold clusterSize
  rw [show (univ.filter fun k => clus k = clus i) = univ.filter fun k => clus k = clus i from rfl]
  ring

omit [DecidableEq U] in
/-- `Var B₁ = p(1 − p) ∑ₖ nₖ²`. -/
lemma var_armCnt1 :
    (design (C := C) p hp0.le hp1.le).Var (armCnt1 clus)
      = p * (1 - p) * ∑ c, (clusterSize clus c : ℝ) ^ 2 := by
  have h := cov_wsum_armCnt1 clus p hp0 hp1 (fun _ => 1)
  simp only [one_mul] at h
  rw [← FiniteDesign.Cov_self]
  change (design (C := C) p hp0.le hp1.le).Cov (fun z => ∑ i, unitTreatInd clus i z)
    (armCnt1 clus) = _
  rw [h, sum_sq_clusterSize_eq_pairs clus]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold clusterSize
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl fun j _ => by simp [eq_comm]

omit [DecidableEq U] in
/-- `Var B₀ = Var B₁ = p(1 − p) ∑ₖ nₖ²`. -/
lemma var_armCnt0 :
    (design (C := C) p hp0.le hp1.le).Var (armCnt0 clus)
      = p * (1 - p) * ∑ c, (clusterSize clus c : ℝ) ^ 2 := by
  rw [← var_armCnt1 clus p hp0 hp1]
  unfold FiniteDesign.Var
  rw [(design (C := C) p hp0.le hp1.le).E_congr (armCnt0_eq clus), FiniteDesign.E_sub,
    FiniteDesign.E_const]
  refine (design (C := C) p hp0.le hp1.le).E_congr fun z => ?_
  rw [armCnt0_eq]; ring

end Moments

/-! ### Two design facts -/

section DesignFacts

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- [Constant shifts leave covariances unchanged](goal): `Cov(a − X, b − Y) = Cov(X, Y)`. -/
lemma cov_const_sub (a b : ℝ) (X Y : Ω → ℝ) :
    D.Cov (fun z => a - X z) (fun z => b - Y z) = D.Cov X Y := by
  unfold FiniteDesign.Cov
  rw [FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_const]
  exact D.E_congr fun z => by ring

end DesignFacts

/-! ### The ratio bias of the difference in means -/

section Bias

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- The [Herfindahl index of cluster shares](goal) `H = ∑ₖ nₖ²/n²` of [a clustering](hyp:clus),
`1/K` for `K` equal clusters. -/
noncomputable def shareH : ℝ :=
  (∑ c, (clusterSize clus c : ℝ) ^ 2) / (Fintype.card U : ℝ) ^ 2

/-- The [leading term of `E[DIM] − E[τ̂_HT]`](goal), `L₁ − L₀` with `L_d = ratioLead` of the
arm total and arm count, under Bernoulli(`p`) cluster randomization. -/
noncomputable def hajekLeadGen : ℝ :=
  ratioLead (design (C := C) p hp0.le hp1.le) (armTot1 clus μ) (armCnt1 clus)
    - ratioLead (design (C := C) p hp0.le hp1.le) (armTot0 clus μ) (armCnt0 clus)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma abs_treatedMean_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y) (z : C → Bool) :
    |treatedMean clus μ z| ≤ Y :=
  abs_div_le_of_abs_le_mul hY0 (armCnt1_nonneg clus z) (abs_armTot1_le clus μ Y hY z)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma abs_controlMean_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y) (z : C → Bool) :
    |controlMean clus μ z| ≤ Y :=
  abs_div_le_of_abs_le_mul hY0 (armCnt0_nonneg clus z) (abs_armTot0_le clus μ Y hY z)

omit [DecidableEq U] in
/-- **Treated arm.** For [outcomes bounded by `Y`](hyp:hY), with or without interference, the
treated mean's ratio bias is its leading term up to [`2Y (1 − p)/p · H`](goal). -/
theorem hajek_treated_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U) :
    |(design (C := C) p hp0.le hp1.le).E (treatedMean clus μ)
        - (design (C := C) p hp0.le hp1.le).E (armTot1 clus μ)
          / (design (C := C) p hp0.le hp1.le).E (armCnt1 clus)
        - ratioLead (design (C := C) p hp0.le hp1.le) (armTot1 clus μ) (armCnt1 clus)|
      ≤ 2 * Y * ((1 - p) / p) * shareH clus := by
  set D := design (C := C) p hp0.le hp1.le
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have hE : D.E (armCnt1 clus) = p * Fintype.card U := E_armCnt1 clus p hp0 hp1
  have hEpos : 0 < D.E (armCnt1 clus) := by rw [hE]; positivity
  have hR : |D.E (armTot1 clus μ) / D.E (armCnt1 clus)| ≤ Y :=
    abs_div_le_of_abs_le_mul hY0 hEpos.le
      ((abs_E_le_E D (abs_armTot1_le clus μ Y hY)).trans (le_of_eq (FiniteDesign.E_const_mul ..)))
  refine (abs_E_ratio_sub_lead_le D _ _ _ hEpos.ne' (treatedMean_mul_armCnt1 clus μ) (2 * Y)
    fun z => (abs_sub _ _).trans (by linarith [abs_treatedMean_le clus μ Y hY0 hY z])).trans
    (le_of_eq ?_)
  rw [var_armCnt1 clus p hp0 hp1, hE]
  unfold shareH
  field_simp

omit [DecidableEq U] in
/-- **Control arm.** As `hajek_treated_le`, with bound [`2Y p/(1 − p) · H`](goal). -/
theorem hajek_control_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U) :
    |(design (C := C) p hp0.le hp1.le).E (controlMean clus μ)
        - (design (C := C) p hp0.le hp1.le).E (armTot0 clus μ)
          / (design (C := C) p hp0.le hp1.le).E (armCnt0 clus)
        - ratioLead (design (C := C) p hp0.le hp1.le) (armTot0 clus μ) (armCnt0 clus)|
      ≤ 2 * Y * (p / (1 - p)) * shareH clus := by
  set D := design (C := C) p hp0.le hp1.le
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have h1p : 0 < 1 - p := by linarith
  have hE : D.E (armCnt0 clus) = (1 - p) * Fintype.card U := E_armCnt0 clus p hp0 hp1
  have hEpos : 0 < D.E (armCnt0 clus) := by rw [hE]; positivity
  have hR : |D.E (armTot0 clus μ) / D.E (armCnt0 clus)| ≤ Y :=
    abs_div_le_of_abs_le_mul hY0 hEpos.le
      ((abs_E_le_E D (abs_armTot0_le clus μ Y hY)).trans (le_of_eq (FiniteDesign.E_const_mul ..)))
  refine (abs_E_ratio_sub_lead_le D _ _ _ hEpos.ne' (controlMean_mul_armCnt0 clus μ) (2 * Y)
    fun z => (abs_sub _ _).trans (by linarith [abs_controlMean_le clus μ Y hY0 hY z])).trans
    (le_of_eq ?_)
  rw [var_armCnt0 clus p hp0 hp1, hE]
  unfold shareH
  field_simp

omit [DecidableEq U] in
/-- **`E A₁/E B₁ − E A₀/E B₀` is the Horvitz–Thompson expectation**, for [a nonempty
population](hyp:hU) and any outcomes. -/
theorem E_tauHat_eq_ratios (hU : 0 < Fintype.card U) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ)
      = (design (C := C) p hp0.le hp1.le).E (armTot1 clus μ)
          / (design (C := C) p hp0.le hp1.le).E (armCnt1 clus)
        - (design (C := C) p hp0.le hp1.le).E (armTot0 clus μ)
          / (design (C := C) p hp0.le hp1.le).E (armCnt0 clus) := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hpt : tauHat p clus μ = fun z => (1 / (Fintype.card U : ℝ)) *
      ((1 / p) * armTot1 clus μ z - (1 / (1 - p)) * armTot0 clus μ z) := by
    funext z
    unfold tauHat armTot1 armTot0
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hpt, FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, E_armCnt1 clus p hp0 hp1, E_armCnt0 clus p hp0 hp1]
  field_simp

omit [DecidableEq U] in
/-- **Both arms.** For [outcomes bounded by `Y`](hyp:hY) and [a nonempty population](hyp:hU),
with or without interference, [`E[A₁/B₁ − A₀/B₀] − E τ̂_HT` is `L₁ − L₀` up to
`2Y((1 − p)/p + p/(1 − p)) H`](goal). -/
theorem hajek_means_le (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U) :
    |(design (C := C) p hp0.le hp1.le).E (fun z => treatedMean clus μ z - controlMean clus μ z)
        - (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ) - hajekLeadGen clus μ p hp0 hp1|
      ≤ 2 * Y * ((1 - p) / p + p / (1 - p)) * shareH clus := by
  rw [FiniteDesign.E_sub, E_tauHat_eq_ratios clus μ p hp0 hp1 hU]
  have h1 := hajek_treated_le clus μ p hp0 hp1 Y hY0 hY hU
  have h0 := hajek_control_le clus μ p hp0 hp1 Y hY0 hY hU
  unfold hajekLeadGen
  calc _ = |((design (C := C) p hp0.le hp1.le).E (treatedMean clus μ)
          - (design (C := C) p hp0.le hp1.le).E (armTot1 clus μ)
            / (design (C := C) p hp0.le hp1.le).E (armCnt1 clus)
          - ratioLead (design (C := C) p hp0.le hp1.le) (armTot1 clus μ) (armCnt1 clus))
        - ((design (C := C) p hp0.le hp1.le).E (controlMean clus μ)
          - (design (C := C) p hp0.le hp1.le).E (armTot0 clus μ)
            / (design (C := C) p hp0.le hp1.le).E (armCnt0 clus)
          - ratioLead (design (C := C) p hp0.le hp1.le) (armTot0 clus μ) (armCnt0 clus))| := by
        congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

end Bias

/-! ### Empty arms -/

section EmptyArms

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- Off `BothArms` one arm is empty, so [the two means differ by at most `Y`](goal). -/
lemma abs_means_sub_le_of_not_bothArms (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (z : C → Bool) (h : ¬ BothArms clus z) :
    |treatedMean clus μ z - controlMean clus μ z| ≤ Y := by
  unfold BothArms at h
  by_cases ht : ∃ i, z (clus i) = true
  · have hc : ∀ i, z (clus i) = true := fun i => by
      by_contra hi
      exact h ⟨ht, i, by simpa using hi⟩
    have : armCnt0 clus z = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [unitTreatInd, treatInd, hc i]
    rw [controlMean_eq_div, this, div_zero, sub_zero]
    exact abs_treatedMean_le clus μ Y hY0 hY z
  · have hc : ∀ i, z (clus i) = false := fun i => by
      by_contra hi
      exact ht ⟨i, by simpa using hi⟩
    have : armCnt1 clus z = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [unitTreatInd, treatInd, hc i]
    rw [treatedMean_eq_div, this, div_zero, zero_sub, abs_neg]
    exact abs_controlMean_le clus μ Y hY0 hY z

omit [DecidableEq U] in
/-- [Setting `dim` to zero on an empty arm moves its mean by at most `Y Pr(empty arm)`](goal),
for [any design](hyp:D). -/
lemma abs_E_dim_sub_le (D : FiniteDesign (C → Bool)) (Y : ℝ) (hY0 : 0 ≤ Y)
    (hY : ∀ i d, |μ i d| ≤ Y) :
    |D.E (dim clus μ) - D.E (fun z => treatedMean clus μ z - controlMean clus μ z)|
      ≤ Y * (1 - D.Pr (BothArms clus)) := by
  rw [← FiniteDesign.E_sub]
  have hb : ∀ z, |dim clus μ z - (treatedMean clus μ z - controlMean clus μ z)|
      ≤ Y * (1 - FiniteDesign.ind (BothArms clus) z) := fun z => by
    unfold dim FiniteDesign.ind
    split_ifs with h
    · simp
    · rw [zero_sub, abs_neg, sub_zero, mul_one]
      exact abs_means_sub_le_of_not_bothArms clus μ Y hY0 hY z h
  refine (abs_E_le_E D hb).trans (le_of_eq ?_)
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_ind]

omit [DecidableEq U] in
/-- [Conditioning on `BothArms` moves `E[dim]` by at most `2Y (1 − P)/P`](goal), where [`P =
Pr(both arms nonempty) > 0`](hyp:hP). -/
lemma abs_condE_dim_sub_le (D : FiniteDesign (C → Bool)) (Y : ℝ) (hY0 : 0 ≤ Y)
    (hY : ∀ i d, |μ i d| ≤ Y) (hP : 0 < D.Pr (BothArms clus)) :
    |condE D (BothArms clus) (dim clus μ) - D.E (dim clus μ)|
      ≤ 2 * Y * (1 - D.Pr (BothArms clus)) / D.Pr (BothArms clus) := by
  rw [condE_dim]
  have hdim : |D.E (dim clus μ)| ≤ 2 * Y := by
    refine (abs_E_le_E D (Y := fun _ => 2 * Y) fun z => ?_).trans
      (le_of_eq (FiniteDesign.E_const ..))
    unfold dim
    have ht := abs_treatedMean_le clus μ Y hY0 hY z
    have hc := abs_controlMean_le clus μ Y hY0 hY z
    split_ifs
    · exact (abs_sub _ _).trans (by linarith)
    · rw [abs_zero]; linarith
  have hP1 : D.Pr (BothArms clus) ≤ 1 := D.Pr_le_one _
  have e : D.E (dim clus μ) / D.Pr (BothArms clus) - D.E (dim clus μ)
      = D.E (dim clus μ) * ((1 - D.Pr (BothArms clus)) / D.Pr (BothArms clus)) := by
    field_simp
  rw [e, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hP.le), mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hdim (div_nonneg (by linarith) hP.le)

omit [DecidableEq U] in
/-- **An arm is empty with exponentially small probability**: at most `(1 − p)^{K'} + p^{K'}`
with [`K'`](goal) the number of nonempty clusters. -/
lemma pr_not_bothArms_le :
    1 - (design (C := C) p hp0.le hp1.le).Pr (BothArms clus)
      ≤ (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card := by
  set S := univ.image clus
  have hpt : ∀ z, 1 - FiniteDesign.ind (BothArms clus) z ≤ T0 S z + T1 S z := fun z => by
    have h0 : 0 ≤ T0 S z := by
      rcases T0_eq_one_or_zero S z with h | h
      · rw [h.1]; norm_num
      · rw [h]
    have h1 : 0 ≤ T1 S z := by
      rcases T1_eq_one_or_zero S z with h | h
      · rw [h.1]; norm_num
      · rw [h]
    unfold FiniteDesign.ind
    split_ifs with h
    · linarith
    · unfold BothArms at h
      by_cases ht : ∃ i, z (clus i) = true
      · have hc : ∀ c ∈ S, z c = true := fun c hc => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
          by_contra hi
          exact h ⟨ht, i, by simpa using hi⟩
        have : T1 S z = 1 := Finset.prod_eq_one fun c hc' => by simp [hc c hc']
        linarith
      · have hc : ∀ c ∈ S, z c = false := fun c hc => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
          by_contra hi
          exact ht ⟨i, by simpa using hi⟩
        have : T0 S z = 1 := Finset.prod_eq_one fun c hc' => by simp [hc c hc']
        linarith
  have := FiniteDesign.E_mono (design (C := C) p hp0.le hp1.le) hpt
  rw [FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_ind, FiniteDesign.E_add,
    E_T0 p hp0.le hp1.le S, E_T1 p hp0.le hp1.le S] at this
  exact this

end EmptyArms

/-! ### Main theorem -/

section Main

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] in
/-- **The Hájek difference in means, any outcomes.** Under Bernoulli(`p`) cluster
randomization with [outcomes bounded by `Y`](hyp:hY), with or without interference,
[`E[DIM | both arms nonempty] − E τ̂_HT` is the leading term `L₁ − L₀` up to
`2Y((1 − p)/p + p/(1 − p)) H + Y q + 2Y q/(1 − q)`](goal), where
[`q = (1 − p)^{K'} + p^{K'} < 1`](hyp:hq) bounds the probability of an empty arm (`K'` nonempty
clusters, so `K' ≥ 2`). -/
theorem hajek_dim_bias (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus μ)
        - (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ) - hajekLeadGen clus μ p hp0 hp1|
      ≤ 2 * Y * ((1 - p) / p + p / (1 - p)) * shareH clus
        + Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
        + 2 * Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
          / (1 - ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)) := by
  set D := design (C := C) p hp0.le hp1.le
  set q := (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card
  set P := D.Pr (BothArms clus)
  have hqP : 1 - P ≤ q := pr_not_bothArms_le clus p hp0 hp1
  have hP : 0 < P := by linarith
  have hP1 : P ≤ 1 := D.Pr_le_one _
  have hmeans := hajek_means_le clus μ p hp0 hp1 Y hY0 hY hU
  have hdim := abs_E_dim_sub_le clus μ D Y hY0 hY
  have hcond := abs_condE_dim_sub_le clus μ D Y hY0 hY hP
  have hfrac : 2 * Y * (1 - P) / P ≤ 2 * Y * q / (1 - q) := by
    rw [div_le_div_iff₀ hP (by linarith)]
    nlinarith
  calc _ = |(condE D (BothArms clus) (dim clus μ) - D.E (dim clus μ))
          + (D.E (dim clus μ) - D.E (fun z => treatedMean clus μ z - controlMean clus μ z))
          + (D.E (fun z => treatedMean clus μ z - controlMean clus μ z) - D.E (tauHat p clus μ)
            - hajekLeadGen clus μ p hp0 hp1)| := by congr 1; ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (condE D (BothArms clus) (dim clus μ) - D.E (dim clus μ))
        (D.E (dim clus μ) - D.E (fun z => treatedMean clus μ z - controlMean clus μ z))
      nlinarith

end Main

/-! ### No interference: the explicit leading term -/

section NoInterference

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (y1 y0 : U → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- The [leading term of the Hájek bias with no interference](goal),
`−(1/n²) [(1 − p)/p (∑ᵢ n_{c(i)} y₁ᵢ − m₁ ∑ₖ nₖ²) − p/(1 − p) (∑ᵢ n_{c(i)} y₀ᵢ − m₀ ∑ₖ nₖ²)]`
with `m_d` the unit mean of [`y_d`](hyp:y1,y0), for [a clustering](hyp:clus) and [a treatment
probability](hyp:p). Since `∑ᵢ n_{c(i)} yᵢ = ∑ₖ nₖ Tₖ`, this is
`clustersel.hajek.hajek_bias_leading_term`. -/
noncomputable def hajekLead : ℝ :=
  -(1 / (Fintype.card U : ℝ) ^ 2) *
    ((1 - p) / p * (∑ i, (clusterSize clus (clus i) : ℝ) * y1 i
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y1 i) * ∑ c, (clusterSize clus c : ℝ) ^ 2)
      - p / (1 - p) * (∑ i, (clusterSize clus (clus i) : ℝ) * y0 i
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y0 i) * ∑ c, (clusterSize clus c : ℝ) ^ 2))

omit [DecidableEq U] in
/-- `∑ᵢ n_{c(i)} = ∑ₖ nₖ²`. -/
lemma sum_clusterSize_comp :
    ∑ i, (clusterSize clus (clus i) : ℝ) = ∑ c, (clusterSize clus c : ℝ) ^ 2 := by
  rw [sum_sq_clusterSize_eq_pairs clus]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold clusterSize
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl fun j _ => by simp [eq_comm]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma armTot1_noInterference (z : C → Bool) :
    armTot1 clus (noInterference y1 y0) z = ∑ i, y1 i * unitTreatInd clus i z := by
  unfold armTot1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [noInterference, lift, unitTreatInd, treatInd]
  split_ifs with h <;> simp [h]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma armTot0_noInterference (z : C → Bool) :
    armTot0 clus (noInterference y1 y0) z = ∑ i, y0 i - ∑ i, y0 i * unitTreatInd clus i z := by
  unfold armTot0
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [noInterference, lift, unitTreatInd, treatInd]
  split_ifs with h <;> simp [h]

omit [DecidableEq U] in
/-- **The leading term with no interference.** For [a nonempty population](hyp:hU),
[`L₁ − L₀` is `hajekLead`](goal). -/
theorem lead_noInterference (hU : 0 < Fintype.card U) :
    hajekLeadGen clus (noInterference y1 y0) p hp0 hp1 = hajekLead clus y1 y0 p := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hEt : ∀ j, (design (C := C) p hp0.le hp1.le).E (unitTreatInd clus j) = p :=
    E_unitTreatInd_design clus p hp0 hp1
  have eA1 : armTot1 clus (noInterference y1 y0) = fun z => ∑ i, y1 i * unitTreatInd clus i z :=
    funext (armTot1_noInterference clus y1 y0)
  have eA0 : armTot0 clus (noInterference y1 y0)
      = fun z => ∑ i, y0 i - ∑ i, y0 i * unitTreatInd clus i z :=
    funext (armTot0_noInterference clus y1 y0)
  have eB0 : armCnt0 clus = fun z => (Fintype.card U : ℝ) - armCnt1 clus z :=
    funext (armCnt0_eq clus)
  have EA1 : (design (C := C) p hp0.le hp1.le).E (fun z => ∑ i, y1 i * unitTreatInd clus i z)
      = p * ∑ i, y1 i := by
    rw [FiniteDesign.E_sum]
    simp only [FiniteDesign.E_const_mul, hEt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have EA0 : (design (C := C) p hp0.le hp1.le).E
      (fun z => ∑ i, y0 i - ∑ i, y0 i * unitTreatInd clus i z) = (1 - p) * ∑ i, y0 i := by
    rw [FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_sum]
    simp only [FiniteDesign.E_const_mul, hEt, ← Finset.sum_mul]
    ring
  have C1 := cov_wsum_armCnt1 clus p hp0 hp1 y1
  have C0 : (design (C := C) p hp0.le hp1.le).Cov
      (fun z => ∑ i, y0 i - ∑ i, y0 i * unitTreatInd clus i z)
      (fun z => (Fintype.card U : ℝ) - armCnt1 clus z)
      = p * (1 - p) * ∑ i, y0 i * clusterSize clus (clus i) := by
    rw [cov_const_sub, cov_wsum_armCnt1 clus p hp0 hp1 y0]
  have V0 : (design (C := C) p hp0.le hp1.le).Var (fun z => (Fintype.card U : ℝ) - armCnt1 clus z)
      = p * (1 - p) * ∑ c, (clusterSize clus c : ℝ) ^ 2 := by
    rw [← eB0]; exact var_armCnt0 clus p hp0 hp1
  have EB0 : (design (C := C) p hp0.le hp1.le).E (fun z => (Fintype.card U : ℝ) - armCnt1 clus z)
      = (1 - p) * Fintype.card U := by
    rw [← eB0]; exact E_armCnt0 clus p hp0 hp1
  unfold hajekLeadGen ratioLead hajekLead
  rw [eA1, eA0, eB0, EA1, EA0, C1, C0, V0, EB0, E_armCnt1 clus p hp0 hp1,
    var_armCnt1 clus p hp0 hp1]
  simp only [mul_comm (y1 _), mul_comm (y0 _)]
  field_simp
  ring

omit [DecidableEq U] in
/-- With no interference [Horvitz–Thompson is unbiased for the average effect](goal), for [a
nonempty population](hyp:hU). -/
theorem E_tauHat_noInterference (hU : 0 < Fintype.card U) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (noInterference y1 y0))
      = gate (noInterference y1 y0) := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  rw [E_tauHat_eq_ratios clus _ p hp0 hp1 hU, E_armCnt1 clus p hp0 hp1,
    E_armCnt0 clus p hp0 hp1,
    (design (C := C) p hp0.le hp1.le).E_congr (armTot1_noInterference clus y1 y0),
    (design (C := C) p hp0.le hp1.le).E_congr (armTot0_noInterference clus y1 y0),
    FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_sum, FiniteDesign.E_sum]
  have hEt : ∀ j, (design (C := C) p hp0.le hp1.le).E (unitTreatInd clus j) = p :=
    E_unitTreatInd_design clus p hp0 hp1
  simp only [FiniteDesign.E_const_mul, hEt, ← Finset.sum_mul]
  unfold gate
  simp only [noInterference, if_true, Bool.false_eq_true, if_false, Finset.sum_sub_distrib]
  field_simp

omit [DecidableEq U] in
/-- `|∑ᵢ n_{c(i)} yᵢ − m ∑ₖ nₖ²| ≤ 2Y ∑ₖ nₖ²` for [values bounded by `Y`](hyp:hY). -/
lemma abs_sizeCov_le (y : U → ℝ) (Y : ℝ) (hY : ∀ i, |y i| ≤ Y) (hU : 0 < Fintype.card U) :
    |∑ i, (clusterSize clus (clus i) : ℝ) * y i
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y i) * ∑ c, (clusterSize clus c : ℝ) ^ 2|
      ≤ 2 * Y * ∑ c, (clusterSize clus c : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  set m := (1 / (Fintype.card U : ℝ)) * ∑ i, y i
  have hm : |m| ≤ Y := by
    have : |∑ i, y i| ≤ Fintype.card U * Y :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => hY i).trans (by simp))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Fintype.card U)]
    rw [one_div, inv_mul_le_iff₀ hn]
    exact this
  rw [← sum_clusterSize_comp clus, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : (0 : ℝ) ≤ clusterSize clus (clus i) := Nat.cast_nonneg _
  rw [show (clusterSize clus (clus i) : ℝ) * y i - m * clusterSize clus (clus i)
      = clusterSize clus (clus i) * (y i - m) by ring, abs_mul, abs_of_nonneg hs]
  have : |y i - m| ≤ 2 * Y := (abs_sub _ _).trans (by linarith [hY i])
  nlinarith

omit [DecidableEq U] in
include hp0 hp1 in
/-- **The leading term is `O(H)`**: [`|hajekLead| ≤ 2Y((1 − p)/p + p/(1 − p)) H`](goal) for
[outcomes bounded by `Y`](hyp:hY1,hY0). -/
theorem abs_hajekLead_le (Y : ℝ) (hY1 : ∀ i, |y1 i| ≤ Y) (hY0 : ∀ i, |y0 i| ≤ Y)
    (hU : 0 < Fintype.card U) :
    |hajekLead clus y1 y0 p| ≤ 2 * Y * ((1 - p) / p + p / (1 - p)) * shareH clus := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have h1p : 0 < 1 - p := by linarith
  have a1 := abs_sizeCov_le clus y1 Y hY1 hU
  have a0 := abs_sizeCov_le clus y0 Y hY0 hU
  unfold hajekLead shareH
  set S := ∑ c, (clusterSize clus c : ℝ) ^ 2
  set X1 := ∑ i, (clusterSize clus (clus i) : ℝ) * y1 i - (1 / (Fintype.card U : ℝ)) * (∑ i, y1 i)
    * S
  set X0 := ∑ i, (clusterSize clus (clus i) : ℝ) * y0 i - (1 / (Fintype.card U : ℝ)) * (∑ i, y0 i)
    * S
  have hw1 : (0 : ℝ) < (1 - p) / p := by positivity
  have hw0 : (0 : ℝ) < p / (1 - p) := by positivity
  have b1 : |(1 - p) / p * X1| ≤ (1 - p) / p * (2 * Y * S) := by
    rw [abs_mul, abs_of_pos hw1]; exact mul_le_mul_of_nonneg_left a1 hw1.le
  have b0 : |p / (1 - p) * X0| ≤ p / (1 - p) * (2 * Y * S) := by
    rw [abs_mul, abs_of_pos hw0]; exact mul_le_mul_of_nonneg_left a0 hw0.le
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Fintype.card U : ℝ) ^ 2)]
  calc _ ≤ 1 / (Fintype.card U : ℝ) ^ 2 * ((1 - p) / p * (2 * Y * S) + p / (1 - p) * (2 * Y * S)) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add b1 b0)) (by positivity)
    _ = _ := by field_simp

omit [DecidableEq U] in
/-- **Equal cluster sizes: the leading term vanishes.** If [every unit's cluster has `s`
units](hyp:hs), [`hajekLead = 0`](goal). -/
theorem hajekLead_eq_zero_of_card (s : ℕ) (hs : ∀ i, clusterSize clus (clus i) = s)
    (hU : 0 < Fintype.card U) : hajekLead clus y1 y0 p = 0 := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hS : ∑ c, (clusterSize clus c : ℝ) ^ 2 = s * Fintype.card U := by
    rw [← sum_clusterSize_comp clus]; simp [hs]; ring
  unfold hajekLead
  simp only [hs, hS, ← Finset.mul_sum]
  field_simp
  ring

omit [DecidableEq U] in
/-- **Hájek's `O(H)` bias, no interference.** Under Bernoulli(`p`) cluster randomization with
[outcomes bounded by `Y`](hyp:hY1,hY0), [a nonempty population](hyp:hU) and [`q = (1 − p)^{K'}
+ p^{K'} < 1`](hyp:hq), [`E[DIM | both arms nonempty]` misses the average treatment effect by at
most `4Y((1 − p)/p + p/(1 − p)) H + Y q + 2Y q/(1 − q)`](goal). -/
theorem hajek_dim_bias_noInterference (Y : ℝ) (hY : 0 ≤ Y) (hY1 : ∀ i, |y1 i| ≤ Y)
    (hY0 : ∀ i, |y0 i| ≤ Y) (hU : 0 < Fintype.card U)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus (noInterference y1 y0))
        - gate (noInterference y1 y0)|
      ≤ 4 * Y * ((1 - p) / p + p / (1 - p)) * shareH clus
        + Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
        + 2 * Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
          / (1 - ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)) := by
  have hμ : ∀ i d, |noInterference y1 y0 i d| ≤ Y := fun i d => by
    unfold noInterference; split_ifs
    · exact hY1 i
    · exact hY0 i
  have h := hajek_dim_bias clus (noInterference y1 y0) p hp0 hp1 Y hY hμ hU hq
  rw [E_tauHat_noInterference clus y1 y0 p hp0 hp1 hU,
    lead_noInterference clus y1 y0 p hp0 hp1 hU] at h
  have hL := abs_hajekLead_le clus y1 y0 p hp0 hp1 Y hY1 hY0 hU
  calc _ = |(condE (design (C := C) p hp0.le hp1.le) (BothArms clus)
          (dim clus (noInterference y1 y0)) - gate (noInterference y1 y0)
          - hajekLead clus y1 y0 p) + hajekLead clus y1 y0 p| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

omit [DecidableEq U] in
/-- **`H ≤ s/n`** when [every unit's cluster has at most `s` units](hyp:hs). -/
lemma shareH_le (s : ℕ) (hs : ∀ i, clusterSize clus (clus i) ≤ s) (hU : 0 < Fintype.card U) :
    shareH clus ≤ s / Fintype.card U := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have hS : ∑ c, (clusterSize clus c : ℝ) ^ 2 ≤ s * Fintype.card U := by
    rw [← sum_clusterSize_comp clus]
    calc ∑ i, (clusterSize clus (clus i) : ℝ) ≤ ∑ _i : U, (s : ℝ) :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast hs i
      _ = s * Fintype.card U := by simp [mul_comm]
  unfold shareH
  rw [div_le_div_iff₀ (by positivity) hn]
  nlinarith

omit [DecidableEq U] in
/-- **Hájek's ratio bias is `O(1/K)`.** With no interference, [outcomes bounded by
`Y`](hyp:hY1,hY0) and [clusters of at most `s` units](hyp:hs), [`E[DIM | both arms nonempty]`
misses the average treatment effect by at most `4Y((1 − p)/p + p/(1 − p)) s/K'` plus the
exponentially small `Y q + 2Y q/(1 − q)`](goal), where `K'` is the number of nonempty clusters
and [`q = (1 − p)^{K'} + p^{K'} < 1`](hyp:hq). -/
theorem hajek_dim_bias_le_div_K (Y : ℝ) (hY : 0 ≤ Y) (hY1 : ∀ i, |y1 i| ≤ Y)
    (hY0 : ∀ i, |y0 i| ≤ Y) (hU : 0 < Fintype.card U) (s : ℕ)
    (hs : ∀ i, clusterSize clus (clus i) ≤ s)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus (noInterference y1 y0))
        - gate (noInterference y1 y0)|
      ≤ 4 * Y * ((1 - p) / p + p / (1 - p)) * (s / (univ.image clus).card)
        + Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
        + 2 * Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
          / (1 - ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)) := by
  have hK : 0 < (univ.image clus).card := by
    obtain ⟨i⟩ : Nonempty U := Fintype.card_pos_iff.mp hU
    exact Finset.card_pos.mpr ⟨clus i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hKn : ((univ.image clus).card : ℝ) ≤ Fintype.card U := by
    exact_mod_cast (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
  have hK' : (0 : ℝ) < (univ.image clus).card := by exact_mod_cast hK
  have hH : shareH clus ≤ s / (univ.image clus).card :=
    (shareH_le clus s hs hU).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK' hKn)
  have h1p : 0 < 1 - p := by linarith
  have hw : 0 ≤ 4 * Y * ((1 - p) / p + p / (1 - p)) := by positivity
  have := hajek_dim_bias_noInterference clus y1 y0 p hp0 hp1 Y hY hY1 hY0 hU hq
  nlinarith [mul_le_mul_of_nonneg_left hH hw]

end NoInterference

end ExperimentLib

/-! ### Deprecated names

These names were `export`ed here before JRN-696. They are `protected`, so a bare name inside
`namespace ExperimentLib` resolves to the canonical declaration when that is opened. -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
protected alias abs_E_le_E := Statistics.DesignBased.abs_E_le_E

end ExperimentLib
