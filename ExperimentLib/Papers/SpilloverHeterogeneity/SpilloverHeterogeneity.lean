/-
M34: the variance that heterogeneous (random) spillover strengths add to the difference in
means (Shirani, Luo, Overman, Xiong & Bayati, arXiv:2502.01106v2, Theorem 4.2 and eq.
(4.7), `var_inflation_DM`), as an exact, finite second-moment computation for any design, any
clustering and any graph. No state evolution and no Gaussianity: only the first two moments of
the spillover weights enter.

**Model.** Units `U`, message sources `κ` (the paper's case is `κ = U`), and cluster assignments
`z : C → Bool` drawn from any design `D` (unit-level randomization is `clus = id`). Unit `i`'s
outcome is `Yᵢ = ∑ₖ Mᵢₖ gₖ(d) + aᵢ(d)` (`spillOutcome`), where `d = lift clus z` is the
unit-level assignment and the messages `gₖ(d)` and the fixed part `aᵢ(d)` (baseline and direct
effect) may depend on the whole assignment. The spillover weights `M` are random: a draw `ξ` from
a design `DM` on a finite type `Ξ`, independent of the assignment (the joint law is
`mixDesign D (fun _ => DM)`), with means `m`, variances `s²`, and zero covariance between
distinct entries. Every choice of `m` and `s² ≥ 0` is realized by independent two-point weights
(`twoPoint_moments`), so these hypotheses are never vacuous.

**Scope.** The paper's model is dynamic, `Y_{t+1} = (A + B_t) g_t(Y_t, W_{t+1}, X) + h_t(…) + ε_t`
with Gaussian `A_{ij} ~ N(μ^{ij}/N, σ²/N)`. Here the messages `gₖ(d)` are fixed functions of the
assignment, independent of the weights. That is the paper's first step (`t = 0`, with `Y_0`
independent of `A`), or any step with a fresh interference matrix. For `t ≥ 1` with a persistent
`A` the messages and the direct terms can depend on `A`; the paper then uses approximate message
passing, which is not formalized. `Dynamic.lean` has the recursion itself, the condition under which
the formulas hold at later periods, and a counterexample without it.

**Results.**
* `dim_eq_sum_dimWeight`: the difference in means is `∑ᵢ cᵢ Yᵢ`, with `cᵢ = 1/n_T` for treated
  units, `−1/n_C` for control units, and `0` everywhere when an arm is empty. The weights sum to
  zero (`sum_dimWeight_eq_zero`), so a term common to all units cancels (`dim_add_common`); with
  row-constant mean weights (the paper's `μ^{ij} ≡ μ`) the mean spillover `μ Ḡ` cancels
  (`dim_spill_rowConstMean`).
* Given the assignment (target 1): the mean is the difference in means under the mean weights
  (`E_dim_spill_cond`), and the variance is `hetVar = ∑ₖ gₖ² ∑ᵢ cᵢ² s²ᵢₖ`
  (`var_dim_spill_cond`); any linear estimator `∑ᵢ wᵢ Yᵢ` has the same form
  (`var_linEst_spill`). Outcome noise adds `∑ᵢ cᵢ² τ²ᵢ` (`var_dim_spill_noise_cond`). A random
  unit-level strength `Mᵢₖ = φᵢ Bᵢₖ` instead gives `∑ᵢ cᵢ² Var(φᵢ) (∑ₖ Bᵢₖ gₖ)²`
  (`var_dim_unitCoef_cond`).
* Over the design (target 2): `Var = E_z[hetVar] + Var_z(DM under m)` (`var_dim_spill`), the
  bias depends on `m` only (`bias_dim_spill`), and the added term is nonnegative
  (`var_dim_spill_ge`).
* Specializations (target 3): constant `s² = σ²/N` gives the paper's
  `(σ²/N)‖g‖²(1/n_T + 1/n_C)` (`hetVar_dense`, `var_dim_spill_dense_balanced`,
  `var_dim_spill_dense_complete`); a graph, `s²ᵢₖ = v·1[k ∈ N(i)]`, gives
  `v ∑ₖ gₖ² (T_k/n_T² + C_k/n_C²)` with `T_k`, `C_k` the treated and control neighbors of `k`
  (`hetVar_graph`, `hetVar_graph_arms`). Under balanced cluster randomization with messages that
  depend on the sender's own arm, the expected term depends on the clustering only through the
  within-cluster edges (`E_hetVar_graph_balanced`), and not at all when the arms have equal size
  or the two messages have equal square (`E_hetVar_graph_balanced_half`,
  `E_hetVar_graph_balanced_sameMsg`).
* Sanity (target 4): `hetVar_nonneg`; `hetVar_eq_zero_iff` (zero iff `s²ᵢₖ gₖ = 0` wherever
  `cᵢ ≠ 0`); with both arms nonempty, zero iff `s²ᵢₖ gₖ = 0` for all `i, k`
  (`hetVar_eq_zero_iff_of_bothArms`).
* Reweighting: any linear estimator whose treated weights sum to `1` and control weights to `−1`
  pays at least `r₀ (1/n_T + 1/n_C)` when every unit's `rᵢ = ∑ₖ gₖ² s²ᵢₖ` is at least `r₀`
  (`reweight_hetVar_ge`), and the difference in means attains it when `rᵢ` is constant
  (`hetVar_of_rowConst`), as in the dense case. On a sparse graph `r₀` can be `0`, and a
  reweighting then removes the term (`reweight_sparse_removes`), so "no reweighting removes
  it" holds for the dense model, not in general.

See `docs/notes/spillover-heterogeneity-proof-check.md`.
-/
module

public import Causalean.Experimentation.TwoStageInterference.Variance
public import ExperimentLib.Results.DiffInMeans
public import ExperimentLib.Core.Design.MixtureDesign
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C Ξ κ : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
  [Fintype Ξ] [Fintype κ]

/-! ### Definitions -/

/-- For [a spillover-weight matrix](hyp:B) (row `i` receives, column `k` sends), [messages that
may depend on the unit-level assignment](hyp:g) and [a fixed part](hyp:a) (baseline and direct
effect), the [outcomes](goal) `Yᵢ(d) = ∑ₖ Bᵢₖ gₖ(d) + aᵢ(d)`. -/
noncomputable def spillOutcome (B : U → κ → ℝ) (g : κ → (U → Bool) → ℝ)
    (a : U → (U → Bool) → ℝ) : U → (U → Bool) → ℝ :=
  fun i d => ∑ k, B i k * g k d + a i d

/-- Under [a clustering](hyp:clus) and [a cluster assignment](hyp:z), the [number of treated
units](goal) `n_T`. -/
noncomputable def nTreated (clus : U → C) (z : C → Bool) : ℝ := ∑ j, unitTreatInd clus j z

/-- Under [a clustering](hyp:clus) and [a cluster assignment](hyp:z), the [number of control
units](goal) `n_C`. -/
noncomputable def nControl (clus : U → C) (z : C → Bool) : ℝ := ∑ j, (1 - unitTreatInd clus j z)

/-- Under [a clustering](hyp:clus) and [a cluster assignment](hyp:z), [unit `i`'s weight in the
difference in means](goal) (hyp:i): `1/n_T` if treated, `−1/n_C` if in control, and `0` when an
arm is empty (the total convention of `dim`). -/
noncomputable def dimWeight (clus : U → C) (z : C → Bool) (i : U) : ℝ :=
  if BothArms clus z then
    unitTreatInd clus i z / nTreated clus z - (1 - unitTreatInd clus i z) / nControl clus z
  else 0

/-- The [variance that random spillover weights add to the difference in means, given the
assignment](goal): `∑ₖ gₖ(d)² ∑ᵢ cᵢ² s²ᵢₖ`, for [a clustering](hyp:clus), [weight
variances](hyp:s2), [messages](hyp:g) and [a cluster assignment](hyp:z). -/
noncomputable def hetVar (clus : U → C) (s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ)
    (z : C → Bool) : ℝ :=
  ∑ k, g k (lift clus z) ^ 2 * ∑ i, dimWeight clus z i ^ 2 * s2 i k

/-! ### The difference in means is linear in the outcomes -/

section Linear

variable (clus : U → C)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- [The difference-in-means estimate is `∑ᵢ cᵢ Yᵢ`](goal) with `cᵢ = dimWeight`, at [every
assignment](hyp:z), for [any potential outcomes](hyp:μ). -/
theorem dim_eq_sum_dimWeight (μ : U → (U → Bool) → ℝ) (z : C → Bool) :
    dim clus μ z = ∑ i, dimWeight clus z i * μ i (lift clus z) := by
  unfold dim dimWeight
  split_ifs with h
  · unfold treatedMean controlMean nTreated nControl
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma unitTreatInd_zero_or_one (i : U) (z : C → Bool) :
    unitTreatInd clus i z = 0 ∨ unitTreatInd clus i z = 1 := by
  unfold unitTreatInd treatInd
  split_ifs <;> simp

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma nTreated_pos (z : C → Bool) (h : BothArms clus z) : 0 < nTreated clus z :=
  sum_unitTreatInd_pos clus z h.1

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma nControl_pos (z : C → Bool) (h : BothArms clus z) : 0 < nControl clus z :=
  sum_one_sub_unitTreatInd_pos clus z h.2

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- With [both arms nonempty](hyp:h), [`cᵢ² = Dᵢ/n_T² + (1 − Dᵢ)/n_C²`](goal). -/
lemma dimWeight_sq (z : C → Bool) (h : BothArms clus z) (i : U) :
    dimWeight clus z i ^ 2
      = unitTreatInd clus i z / nTreated clus z ^ 2
        + (1 - unitTreatInd clus i z) / nControl clus z ^ 2 := by
  have hT := (nTreated_pos clus z h).ne'
  have hC := (nControl_pos clus z h).ne'
  unfold dimWeight
  rw [if_pos h]
  rcases unitTreatInd_zero_or_one clus i z with h0 | h1
  · rw [h0]; field_simp; ring
  · rw [h1]; field_simp; ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- With [both arms nonempty](hyp:h), [`∑ᵢ cᵢ² xᵢ = (1/n_T²) ∑_{treated} xᵢ + (1/n_C²)
∑_{control} xᵢ`](goal) for [any unit quantities](hyp:x). -/
lemma sum_dimWeight_sq_mul (z : C → Bool) (h : BothArms clus z) (x : U → ℝ) :
    ∑ i, dimWeight clus z i ^ 2 * x i
      = (∑ i, unitTreatInd clus i z * x i) / nTreated clus z ^ 2
        + (∑ i, (1 - unitTreatInd clus i z) * x i) / nControl clus z ^ 2 := by
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dimWeight_sq clus z h]
  ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- With [both arms nonempty](hyp:h), [`∑ᵢ cᵢ² = 1/n_T + 1/n_C`](goal). -/
lemma sum_dimWeight_sq (z : C → Bool) (h : BothArms clus z) :
    ∑ i, dimWeight clus z i ^ 2 = 1 / nTreated clus z + 1 / nControl clus z := by
  have hT := (nTreated_pos clus z h).ne'
  have hC := (nControl_pos clus z h).ne'
  have := sum_dimWeight_sq_mul clus z h (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  change nTreated clus z / nTreated clus z ^ 2 + nControl clus z / nControl clus z ^ 2 = _
  field_simp

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma dimWeight_ne_zero (z : C → Bool) (h : BothArms clus z) (i : U) : dimWeight clus z i ≠ 0 := by
  intro h0
  have hsq := dimWeight_sq clus z h i
  rw [h0] at hsq
  have hT := nTreated_pos clus z h
  have hC := nControl_pos clus z h
  rcases unitTreatInd_zero_or_one clus i z with e | e <;> rw [e] at hsq
  · have : 0 < (1 - 0) / nControl clus z ^ 2 := by positivity
    linarith [show (0 : ℝ) / nTreated clus z ^ 2 = 0 by simp]
  · have : 0 < 1 / nTreated clus z ^ 2 := by positivity
    linarith [show (1 - 1 : ℝ) / nControl clus z ^ 2 = 0 by simp]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma nTreated_eq_card (z : C → Bool) :
    nTreated clus z = ((univ.filter (fun i => lift clus z i = true)).card : ℝ) := by
  unfold nTreated unitTreatInd treatInd
  rw [Finset.sum_boole]
  rfl

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma nControl_eq_card (z : C → Bool) :
    nControl clus z = ((univ.filter (fun i => lift clus z i = false)).card : ℝ) := by
  unfold nControl unitTreatInd treatInd
  have : ∀ j, (1 : ℝ) - (if z (clus j) = true then 1 else 0)
      = if lift clus z j = false then 1 else 0 := fun j => by
    unfold lift; by_cases hj : z (clus j) = true <;> simp [hj]
  simp only [this]
  rw [Finset.sum_boole]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- The difference in means is a member of the reweighting class: with [both arms
nonempty](hyp:h), [its treated weights sum to `1` and its control weights to `−1`](goal). -/
lemma sum_dimWeight_arms (z : C → Bool) (h : BothArms clus z) :
    ∑ i ∈ univ.filter (fun i => lift clus z i = true), dimWeight clus z i = 1 ∧
      ∑ i ∈ univ.filter (fun i => lift clus z i = false), dimWeight clus z i = -1 := by
  have hT := (nTreated_pos clus z h).ne'
  have hC := (nControl_pos clus z h).ne'
  have hw : ∀ i, dimWeight clus z i
      = (if lift clus z i = true then 1 / nTreated clus z else -1 / nControl clus z) := fun i => by
    unfold dimWeight unitTreatInd treatInd lift
    rw [if_pos h]
    by_cases hi : z (clus i) = true
    · simp [hi]
    · simp [hi]; ring
  have hcardT := (nTreated_eq_card clus z).symm
  have hcardC := (nControl_eq_card clus z).symm
  constructor
  · rw [Finset.sum_congr rfl fun i hi => by
      rw [hw, if_pos (Finset.mem_filter.mp hi).2], Finset.sum_const, nsmul_eq_mul, hcardT]
    field_simp
  · rw [Finset.sum_congr rfl fun i hi => by
      rw [hw, if_neg (by simp [(Finset.mem_filter.mp hi).2])], Finset.sum_const, nsmul_eq_mul,
      hcardC]
    field_simp

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- [The difference-in-means weights sum to zero](goal) at [every assignment](hyp:z): with both
arms nonempty the arms contribute `1` and `−1`, and otherwise every weight is `0`. -/
lemma sum_dimWeight_eq_zero (z : C → Bool) : ∑ i, dimWeight clus z i = 0 := by
  by_cases h : BothArms clus z
  · obtain ⟨hT, hC⟩ := sum_dimWeight_arms clus z h
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => lift clus z i = true), hT]
    have : univ.filter (fun i => ¬ lift clus z i = true)
        = univ.filter (fun i => lift clus z i = false) := by
      ext i; simp
    rw [this, hC]; ring
  · simp [dimWeight, h]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **A term common to all units cancels.** Adding [the same amount `b(d)` to every unit's
outcome](hyp:b) leaves [the difference in means unchanged](goal), at [every assignment](hyp:z). -/
theorem dim_add_common (μ : U → (U → Bool) → ℝ) (b : (U → Bool) → ℝ) (z : C → Bool) :
    dim clus (fun i d => b d + μ i d) z = dim clus μ z := by
  rw [dim_eq_sum_dimWeight, dim_eq_sum_dimWeight]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_dimWeight_eq_zero, zero_mul,
    zero_add]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **The paper's cancellation of global interference.** If [the mean spillover
`∑ₖ mᵢₖ gₖ(d)` is the same for every unit](hyp:hrow) (the paper's `μ^{ij} ≡ μ`, where it is
`μ Ḡ`), then [the difference in means under the mean weights is the difference in means of the
fixed part `a` alone](goal): the mean spillover cancels, so it enters the bias only through the
target. -/
theorem dim_spill_rowConstMean (m : U → κ → ℝ) (g : κ → (U → Bool) → ℝ)
    (a : U → (U → Bool) → ℝ) (b : (U → Bool) → ℝ) (hrow : ∀ i d, ∑ k, m i k * g k d = b d)
    (z : C → Bool) :
    dim clus (spillOutcome m g a) z = dim clus a z := by
  have : spillOutcome m g a = fun i d => b d + a i d := by
    funext i d; simp only [spillOutcome, hrow]
  rw [this, dim_add_common]

end Linear

/-! ### Moments over the spillover weights, given the assignment -/

section Moments

lemma spill_cov_add_left (DM : FiniteDesign Ξ) (X Y Z : Ξ → ℝ) :
    DM.Cov (fun ξ => X ξ + Y ξ) Z = DM.Cov X Z + DM.Cov Y Z := by
  simp only [FiniteDesign.Cov_eq, add_mul, FiniteDesign.E_add]
  ring

lemma spill_cov_add_right (DM : FiniteDesign Ξ) (X Y Z : Ξ → ℝ) :
    DM.Cov X (fun ξ => Y ξ + Z ξ) = DM.Cov X Y + DM.Cov X Z := by
  rw [DM.Cov_comm, spill_cov_add_left, DM.Cov_comm Y, DM.Cov_comm Z]

/-- For [pairwise uncorrelated variables](hyp:h), [`Var(∑ᵢ wᵢ Xᵢ + c) = ∑ᵢ wᵢ² Var Xᵢ`](goal). -/
theorem spill_var_sum_uncorr {ι : Type*} [Fintype ι] (DM : FiniteDesign Ξ) (X : ι → Ξ → ℝ)
    (w : ι → ℝ) (c : ℝ) (h : ∀ i j, i ≠ j → DM.Cov (X i) (X j) = 0) :
    DM.Var (fun ξ => ∑ i, w i * X i ξ + c) = ∑ i, w i ^ 2 * DM.Var (X i) := by
  rw [Causalean.Experimentation.TwoStageInterference.FiniteDesign.Var_add_const DM
      (fun ξ => ∑ i, w i * X i ξ) c,
    DM.Var_linear_comb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [h i j (Ne.symm hji), mul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), FiniteDesign.Cov_self]
  ring

omit [Fintype U] [DecidableEq U] in
/-- With [weights of mean `m`](hyp:hmean), [the expected outcome is the outcome under the mean
weights](goal). -/
lemma E_spillOutcome (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (m : U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k) (i : U) (d : U → Bool) :
    DM.E (fun ξ => spillOutcome (M ξ) g a i d) = spillOutcome m g a i d := by
  unfold spillOutcome
  rw [FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [FiniteDesign.E_mul_const, hmean]

omit [DecidableEq U] in
/-- **Mean of a linear estimator.** With [weights of mean `m`](hyp:hmean), [the expectation over
the weights of `∑ᵢ wᵢ Yᵢ` is its value under the mean weights](goal), for [any estimator
weights](hyp:w) and [any assignment](hyp:d). -/
theorem E_linEst_spill (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (m : U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k) (w : U → ℝ) (d : U → Bool) :
    DM.E (fun ξ => ∑ i, w i * spillOutcome (M ξ) g a i d)
      = ∑ i, w i * spillOutcome m g a i d := by
  rw [FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [FiniteDesign.E_const_mul, E_spillOutcome DM M m g a hmean]

omit [DecidableEq U] in
/-- **Variance of a linear estimator, rows uncorrelated.** If [weights in different rows are
uncorrelated](hyp:hrow), [the variance over the weights of `∑ᵢ wᵢ Yᵢ` is `∑ᵢ wᵢ² Var(Rᵢ)`](goal),
with `Rᵢ = ∑ₖ Mᵢₖ gₖ(d)` unit `i`'s random spillover: it enters like heteroskedastic unit noise.
Weights within a row may be correlated. -/
theorem var_linEst_spill_rows (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hrow : ∀ i i', i ≠ i' → ∀ k k', DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (w : U → ℝ) (d : U → Bool) :
    DM.Var (fun ξ => ∑ i, w i * spillOutcome (M ξ) g a i d)
      = ∑ i, w i ^ 2 * DM.Var (fun ξ => ∑ k, M ξ i k * g k d) := by
  have hform : ∀ ξ, ∑ i, w i * spillOutcome (M ξ) g a i d
      = ∑ i, w i * (fun i ξ => ∑ k, M ξ i k * g k d) i ξ + ∑ i, w i * a i d := fun ξ => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [spillOutcome]
    ring
  rw [DM.Var_congr hform, spill_var_sum_uncorr]
  intro i i' hii'
  rw [DM.Cov_congr (X' := fun ξ => ∑ k, g k d * (fun k ξ => M ξ i k) k ξ)
    (Y' := fun ξ => ∑ k, g k d * (fun k ξ => M ξ i' k) k ξ)
    (fun ξ => Finset.sum_congr rfl fun k _ => mul_comm _ _)
    (fun ξ => Finset.sum_congr rfl fun k _ => mul_comm _ _), DM.Cov_linear_comb]
  exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => by
    rw [hrow i i' hii' k k', mul_zero]

omit [DecidableEq U] in
/-- **Variance of a linear estimator (the paper's model).** If [distinct weights are
uncorrelated](hyp:hcov) with [variances `s²`](hyp:hvar), [the variance over the weights of
`∑ᵢ wᵢ Yᵢ` is `∑ₖ gₖ(d)² ∑ᵢ wᵢ² s²ᵢₖ`](goal), for [any estimator weights](hyp:w) and [any
assignment](hyp:d). -/
theorem var_linEst_spill (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (s2 : U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = s2 i k) (w : U → ℝ) (d : U → Bool) :
    DM.Var (fun ξ => ∑ i, w i * spillOutcome (M ξ) g a i d)
      = ∑ k, g k d ^ 2 * ∑ i, w i ^ 2 * s2 i k := by
  rw [var_linEst_spill_rows DM M g a
    (fun i i' h k k' => hcov i k i' k' (fun e => h (Prod.mk.inj e).1)) w d]
  have hrowvar : ∀ i, DM.Var (fun ξ => ∑ k, M ξ i k * g k d) = ∑ k, g k d ^ 2 * s2 i k :=
    fun i => by
      have := spill_var_sum_uncorr DM (fun k ξ => M ξ i k) (fun k => g k d) 0
        (fun k k' hk => hcov i k i k' (fun e => hk (Prod.mk.inj e).2))
      simp only [add_zero, hvar] at this
      rw [← this]
      exact DM.Var_congr fun ξ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [hrowvar, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

variable (clus : U → C)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Target 1, mean.** With [weights of mean `m`](hyp:hmean), at [any assignment](hyp:z), [the
expected difference in means over the weights is the difference in means under the mean
weights](goal). -/
theorem E_dim_spill_cond (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (m : U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k) (z : C → Bool) :
    DM.E (fun ξ => dim clus (spillOutcome (M ξ) g a) z) = dim clus (spillOutcome m g a) z := by
  rw [DM.E_congr fun ξ => dim_eq_sum_dimWeight clus _ z, dim_eq_sum_dimWeight]
  exact E_linEst_spill DM M m g a hmean _ _

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Target 1, variance.** If [distinct weights are uncorrelated](hyp:hcov) with [variances
`s²`](hyp:hvar), then at [any assignment](hyp:z) [the variance of the difference in means over
the weights is `hetVar = ∑ₖ gₖ² ∑ᵢ cᵢ² s²ᵢₖ`](goal). -/
theorem var_dim_spill_cond (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (s2 : U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = s2 i k) (z : C → Bool) :
    DM.Var (fun ξ => dim clus (spillOutcome (M ξ) g a) z) = hetVar clus s2 g z := by
  rw [DM.Var_congr fun ξ => dim_eq_sum_dimWeight clus _ z]
  exact var_linEst_spill DM M s2 g a hcov hvar _ _

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Outcome noise.** With `Yᵢ = ∑ₖ Mᵢₖ gₖ + aᵢ + εᵢ`, where [distinct weights are
uncorrelated](hyp:hcov) with [variances `s²`](hyp:hvar), [the noise is uncorrelated across
units](hyp:hεcov) with [variances `τ²`](hyp:hεvar), and [weights and noise are
uncorrelated](hyp:hMε), [the variance over weights and noise of the difference in means is
`hetVar + ∑ᵢ cᵢ² τ²ᵢ`](goal). -/
theorem var_dim_spill_noise_cond (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (ε : Ξ → U → ℝ)
    (s2 : U → κ → ℝ) (τ2 : U → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = s2 i k)
    (hεcov : ∀ i i', i ≠ i' → DM.Cov (fun ξ => ε ξ i) (fun ξ => ε ξ i') = 0)
    (hεvar : ∀ i, DM.Var (fun ξ => ε ξ i) = τ2 i)
    (hMε : ∀ i k i', DM.Cov (fun ξ => M ξ i k) (fun ξ => ε ξ i') = 0) (z : C → Bool) :
    DM.Var (fun ξ => dim clus (spillOutcome (M ξ) g (fun i d => a i d + ε ξ i)) z)
      = hetVar clus s2 g z + ∑ i, dimWeight clus z i ^ 2 * τ2 i := by
  have hform : ∀ ξ, dim clus (spillOutcome (M ξ) g (fun i d => a i d + ε ξ i)) z
      = ∑ i, dimWeight clus z i
          * (fun i ξ => ∑ k, g k (lift clus z) * M ξ i k + ε ξ i) i ξ
        + ∑ i, dimWeight clus z i * a i (lift clus z) := fun ξ => by
    rw [dim_eq_sum_dimWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [spillOutcome]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (M ξ i k) (g k (lift clus z))]
    ring
  -- a weighted row sum is uncorrelated with anything uncorrelated with each of its entries
  have hsumcov : ∀ i (Y : Ξ → ℝ), (∀ k, DM.Cov (fun ξ => M ξ i k) Y = 0) →
      DM.Cov (fun ξ => ∑ k, g k (lift clus z) * M ξ i k) Y = 0 := fun i Y hY => by
    rw [DM.Cov_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [DM.Cov_const_mul_left, hY k, mul_zero]
  have hrowsum : ∀ i i', i ≠ i' →
      DM.Cov (fun ξ => ∑ k, g k (lift clus z) * M ξ i k)
        (fun ξ => ∑ k, g k (lift clus z) * M ξ i' k) = 0 :=
    fun i i' h => hsumcov i _ fun k => by
      rw [DM.Cov_comm, DM.Cov_sum_left]
      exact Finset.sum_eq_zero fun k' _ => by
        rw [DM.Cov_const_mul_left, DM.Cov_comm, hcov i k i' k' (fun e => h (Prod.mk.inj e).1),
          mul_zero]
  have hcovR : ∀ i i', i ≠ i' →
      DM.Cov (fun ξ => ∑ k, g k (lift clus z) * M ξ i k + ε ξ i)
        (fun ξ => ∑ k, g k (lift clus z) * M ξ i' k + ε ξ i') = 0 := fun i i' h => by
    rw [spill_cov_add_left, spill_cov_add_right, spill_cov_add_right, hrowsum i i' h,
      hsumcov i _ fun k => hMε i k i',
      DM.Cov_comm (fun ξ => ε ξ i) (fun ξ => ∑ k, g k (lift clus z) * M ξ i' k),
      hsumcov i' _ fun k => hMε i' k i, hεcov i i' h]
    ring
  have hvarR : ∀ i, DM.Var (fun ξ => ∑ k, g k (lift clus z) * M ξ i k + ε ξ i)
      = ∑ k, g k (lift clus z) ^ 2 * s2 i k + τ2 i := fun i => by
    have hrow := spill_var_sum_uncorr DM (fun k ξ => M ξ i k) (fun k => g k (lift clus z)) 0
      (fun k k' hk => hcov i k i k' (fun e => hk (Prod.mk.inj e).2))
    simp only [add_zero, hvar] at hrow
    rw [← FiniteDesign.Cov_self, spill_cov_add_left, spill_cov_add_right, spill_cov_add_right,
      hsumcov i _ fun k => hMε i k i,
      DM.Cov_comm (fun ξ => ε ξ i) (fun ξ => ∑ k, g k (lift clus z) * M ξ i k),
      hsumcov i _ fun k => hMε i k i, FiniteDesign.Cov_self, FiniteDesign.Cov_self, hrow, hεvar]
    ring
  rw [DM.Var_congr hform, spill_var_sum_uncorr DM _ _ _ hcovR]
  simp only [hvarR, mul_add, Finset.sum_add_distrib]
  congr 1
  unfold hetVar
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **A random unit-level spillover strength.** With weights `Mᵢₖ = φᵢ Bᵢₖ` for [a fixed
kernel](hyp:B) and [unit strengths uncorrelated across units](hyp:hcov) with [variances
`v`](hyp:hvar), [the variance of the difference in means over the strengths is
`∑ᵢ cᵢ² vᵢ (∑ₖ Bᵢₖ gₖ)²`](goal): unit `i`'s squared exposure, not its neighbor count. -/
theorem var_dim_unitCoef_cond (DM : FiniteDesign Ξ) (φ : Ξ → U → ℝ) (B : U → κ → ℝ)
    (v : U → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hcov : ∀ i i', i ≠ i' → DM.Cov (fun ξ => φ ξ i) (fun ξ => φ ξ i') = 0)
    (hvar : ∀ i, DM.Var (fun ξ => φ ξ i) = v i) (z : C → Bool) :
    DM.Var (fun ξ => dim clus (spillOutcome (fun i k => φ ξ i * B i k) g a) z)
      = ∑ i, dimWeight clus z i ^ 2 * v i * (∑ k, B i k * g k (lift clus z)) ^ 2 := by
  have hform : ∀ ξ, dim clus (spillOutcome (fun i k => φ ξ i * B i k) g a) z
      = ∑ i, (dimWeight clus z i * ∑ k, B i k * g k (lift clus z)) * (fun i ξ => φ ξ i) i ξ
        + ∑ i, dimWeight clus z i * a i (lift clus z) := fun ξ => by
    rw [dim_eq_sum_dimWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [spillOutcome]
    rw [show ∑ k, φ ξ i * B i k * g k (lift clus z) = φ ξ i * ∑ k, B i k * g k (lift clus z) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
    ring
  rw [DM.Var_congr hform, spill_var_sum_uncorr DM (fun i ξ => φ ξ i) _ _ hcov]
  exact Finset.sum_congr rfl fun i _ => by rw [hvar]; ring

end Moments

/-! ### Over the design: law of total variance and bias -/

section Total

variable (clus : U → C)

omit [DecidableEq U] in
/-- **Target 2.** Draw [the assignment from any design](hyp:D) and, independently, [the spillover
weights](hyp:DM) with [means `m`](hyp:hmean), [zero covariance between distinct
entries](hyp:hcov) and [variances `s²`](hyp:hvar). Then [the variance of the difference in means
is `E_z[hetVar] + Var_z(DM under the mean weights)`](goal). For the convention that conditions on
both arms being nonempty, take `D` supported on `BothArms`. -/
theorem var_dim_spill (D : FiniteDesign (C → Bool)) (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ)
    (m s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = s2 i k) :
    (mixDesign D (fun _ => DM)).Var (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1)
      = D.E (hetVar clus s2 g) + D.Var (dim clus (spillOutcome m g a)) := by
  rw [var_mixDesign]
  congr 1
  · exact D.E_congr fun z => var_dim_spill_cond clus DM M s2 g a hcov hvar z
  · exact D.Var_congr fun z => E_dim_spill_cond clus DM M m g a hmean z

omit [DecidableEq U] in
/-- With [weights of mean `m`](hyp:hmean), [the expected GATE over the weights is the GATE under
the mean weights](goal). -/
lemma E_gate_spill (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (m : U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k) :
    DM.E (fun ξ => gate (spillOutcome (M ξ) g a)) = gate (spillOutcome m g a) := by
  unfold gate
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [FiniteDesign.E_sub, E_spillOutcome DM M m g a hmean, E_spillOutcome DM M m g a hmean]

omit [DecidableEq U] in
/-- **The bias depends on the mean weights only.** Under [any design](hyp:D) and [independent
weights of mean `m`](hyp:hmean), [`E[DM − GATE]` equals `E_z[DM under m] − GATE under m`](goal):
heterogeneity in spillover strength (the variances `s²`) does not enter. -/
theorem bias_dim_spill (D : FiniteDesign (C → Bool)) (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ)
    (m : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k) :
    (mixDesign D (fun _ => DM)).E
        (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1 - gate (spillOutcome (M ω.2) g a))
      = D.E (dim clus (spillOutcome m g a)) - gate (spillOutcome m g a) := by
  rw [E_mixDesign]
  have hz : ∀ z, DM.E (fun ξ => dim clus (spillOutcome (M ξ) g a) z
      - gate (spillOutcome (M ξ) g a))
      = dim clus (spillOutcome m g a) z - gate (spillOutcome m g a) := fun z => by
    rw [FiniteDesign.E_sub, E_dim_spill_cond clus DM M m g a hmean,
      E_gate_spill DM M m g a hmean]
  rw [D.E_congr hz, FiniteDesign.E_sub, FiniteDesign.E_const]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Target 4, sign.** With [nonnegative weight variances](hyp:hs2), [`hetVar ≥ 0`](goal). -/
theorem hetVar_nonneg (s2 : U → κ → ℝ) (hs2 : ∀ i k, 0 ≤ s2 i k) (g : κ → (U → Bool) → ℝ)
    (z : C → Bool) : 0 ≤ hetVar clus s2 g z :=
  Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hs2 i k))

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Target 4, zero.** With [nonnegative weight variances](hyp:hs2), [`hetVar = 0` iff
`s²ᵢₖ gₖ = 0` for every unit with `cᵢ ≠ 0` and every source](goal). -/
theorem hetVar_eq_zero_iff (s2 : U → κ → ℝ) (hs2 : ∀ i k, 0 ≤ s2 i k) (g : κ → (U → Bool) → ℝ)
    (z : C → Bool) :
    hetVar clus s2 g z = 0
      ↔ ∀ i k, dimWeight clus z i ≠ 0 → s2 i k * g k (lift clus z) = 0 := by
  have hexp : hetVar clus s2 g z
      = ∑ k, ∑ i, g k (lift clus z) ^ 2 * (dimWeight clus z i ^ 2 * s2 i k) := by
    unfold hetVar
    simp only [Finset.mul_sum]
  have hterm : ∀ k i, 0 ≤ g k (lift clus z) ^ 2 * (dimWeight clus z i ^ 2 * s2 i k) :=
    fun k i => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hs2 i k))
  rw [hexp, Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun i _ => hterm k i]
  simp only [Finset.mem_univ, true_implies,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm _ i]
  constructor
  · intro h i k hc
    have := h k i
    simp only [mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      hc, false_or] at this
    rcases this with h1 | h1 <;> simp [h1]
  · intro h k i
    by_cases hc : dimWeight clus z i = 0
    · simp [hc]
    · rcases mul_eq_zero.mp (h i k hc) with h1 | h1 <;> simp [h1]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- With [both arms nonempty](hyp:hz) every unit has `cᵢ ≠ 0`, so [`hetVar = 0` iff
`s²ᵢₖ gₖ = 0` for all `i, k`](goal), for [nonnegative weight variances](hyp:hs2). -/
theorem hetVar_eq_zero_iff_of_bothArms (s2 : U → κ → ℝ) (hs2 : ∀ i k, 0 ≤ s2 i k)
    (g : κ → (U → Bool) → ℝ) (z : C → Bool) (hz : BothArms clus z) :
    hetVar clus s2 g z = 0 ↔ ∀ i k, s2 i k * g k (lift clus z) = 0 := by
  rw [hetVar_eq_zero_iff clus s2 hs2 g z]
  exact ⟨fun h i k => h i k (dimWeight_ne_zero clus z hz i), fun h i k _ => h i k⟩

omit [DecidableEq U] in
/-- **The added variance is nonnegative.** Under the hypotheses of `var_dim_spill`, [the variance
of the difference in means is at least the variance it would have with the mean weights](goal);
the gap is `E_z[hetVar] ≥ 0`. -/
theorem var_dim_spill_ge (D : FiniteDesign (C → Bool)) (DM : FiniteDesign Ξ)
    (M : Ξ → U → κ → ℝ) (m s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = s2 i k) :
    D.Var (dim clus (spillOutcome m g a))
      ≤ (mixDesign D (fun _ => DM)).Var (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1) := by
  rw [var_dim_spill clus D DM M m s2 g a hmean hcov hvar]
  have hs2 : ∀ i k, 0 ≤ s2 i k := fun i k => by
    rw [← hvar]; exact DM.E_nonneg fun _ => sq_nonneg _
  linarith [D.E_nonneg fun z => hetVar_nonneg clus s2 hs2 g z]

end Total

/-! ### Specializations: dense weights (the paper) and a sparse graph -/

section Special

variable (clus : U → C)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- If [every unit's `rᵢ = ∑ₖ gₖ² s²ᵢₖ` equals `r₀`](hyp:hr) and [both arms are
nonempty](hyp:hz), [`hetVar = r₀ (1/n_T + 1/n_C)`](goal). -/
theorem hetVar_of_rowConst (s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (z : C → Bool)
    (hz : BothArms clus z) (r₀ : ℝ) (hr : ∀ i, ∑ k, g k (lift clus z) ^ 2 * s2 i k = r₀) :
    hetVar clus s2 g z = r₀ * (1 / nTreated clus z + 1 / nControl clus z) := by
  unfold hetVar
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← sum_dimWeight_sq clus z hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hr i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Target 3a, the paper's formula.** With [the same weight variance `σ²/N` for every
pair](hyp:σ2) (dense i.i.d. interference, `κ = U`) and [both arms nonempty](hyp:hz),
[`hetVar = (σ²/N) ‖g‖² (1/n_T + 1/n_C)`](goal). -/
theorem hetVar_dense (σ2 : ℝ) (g : U → (U → Bool) → ℝ) (z : C → Bool) (hz : BothArms clus z) :
    hetVar clus (fun _ _ => σ2 / Fintype.card U) g z
      = σ2 / Fintype.card U * (∑ k, g k (lift clus z) ^ 2)
          * (1 / nTreated clus z + 1 / nControl clus z) := by
  rw [hetVar_of_rowConst clus _ g z hz (σ2 / Fintype.card U * ∑ k, g k (lift clus z) ^ 2)
    fun i => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]

omit [DecidableEq U] in
/-- Under [the balanced design](hyp:hn) with [every cluster of size `m`](hyp:hsize), [`n_T = m n₁`
and `n_C = m (K − n₁)` on every assignment it can draw](goal). -/
lemma arms_balanced (msz n₁ : ℕ) (hsize : ∀ c, (univ.filter fun i => clus i = c).card = msz)
    {S : {S : Finset C // S.card = n₁}} :
    nTreated clus (fun c => decide (c ∈ S.val)) = msz * n₁ ∧
      nControl clus (fun c => decide (c ∈ S.val)) = msz * ((Fintype.card C : ℝ) - n₁) := by
  have hT := sum_unitTreatInd_of_card clus msz n₁ hsize _ (card_filter_decide_mem S)
  refine ⟨hT, ?_⟩
  unfold nControl
  rw [Finset.sum_sub_distrib, hT]
  have := card_eq_of_card clus msz hsize
  simp [this]
  ring

omit [DecidableEq U] in
/-- **Target 3a over the design.** Under [the balanced design](hyp:hn) treating [`n₁` of the `K`
clusters](hyp:h0,h1), [all of the same positive size `m`](hyp:hsize,hm), with [independent
weights](hyp:DM) of [means `m̄`](hyp:hmean), [zero covariance between distinct
entries](hyp:hcov) and [the same variance `σ²/N`](hyp:hvar), [`Var(DM) = (σ²/N)(1/n_T + 1/n_C)
E_z‖g‖² + Var_z(DM under m̄)`](goal) with `n_T = m n₁` and `n_C = m (K − n₁)`. -/
theorem var_dim_spill_dense_balanced (msz n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = msz) (hm : 0 < msz)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
    (DM : FiniteDesign Ξ) (M : Ξ → U → U → ℝ) (mbar : U → U → ℝ) (σ2 : ℝ)
    (g : U → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = mbar i k)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = σ2 / Fintype.card U) :
    (mixDesign (balancedDesign (C := C) n₁ hn) (fun _ => DM)).Var
        (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1)
      = σ2 / Fintype.card U * (1 / ((msz : ℝ) * n₁) + 1 / ((msz : ℝ) * (Fintype.card C - n₁)))
          * (balancedDesign (C := C) n₁ hn).E (fun z => ∑ k, g k (lift clus z) ^ 2)
        + (balancedDesign (C := C) n₁ hn).Var (dim clus (spillOutcome mbar g a)) := by
  rw [var_dim_spill clus _ DM M mbar _ g a hmean hcov hvar]
  congr 1
  rw [balancedDesign, Statistics.DesignBased.E_crdOn, Statistics.DesignBased.E_crdOn,
    ← FiniteDesign.E_const_mul]
  refine FiniteDesign.E_congr _ fun S => ?_
  obtain ⟨hT, hC⟩ := arms_balanced clus msz n₁ hsize (S := S)
  rw [hetVar_dense clus σ2 g _ (bothArms_of_card clus msz n₁ hsize hm h0 h1 _
    (card_filter_decide_mem S)), hT, hC]
  ring

/-- **Complete randomization of units** (the paper's own examples use Bernoulli assignment, of
which this is the law given the number treated). Under [complete randomization of `n_T` of the `N`
units](hyp:hn) with [`0 < n_T < N`](hyp:h0,h1) and independent weights of [mean `m̄`](hyp:hmean),
[zero covariance between distinct entries](hyp:hcov) and [variance `σ²/N`](hyp:hvar),
[`Var(DM) = (σ²/N)(1/n_T + 1/n_C) E‖g‖² + Var(DM under m̄)`](goal). -/
theorem var_dim_spill_dense_complete (nT : ℕ) (hn : nT ≤ Fintype.card U) (h0 : 0 < nT)
    (h1 : nT < Fintype.card U) (DM : FiniteDesign Ξ) (M : Ξ → U → U → ℝ) (mbar : U → U → ℝ)
    (σ2 : ℝ) (g : U → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = mbar i k)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = σ2 / Fintype.card U) :
    (mixDesign (balancedDesign (C := U) nT hn) (fun _ => DM)).Var
        (fun ω => dim id (spillOutcome (M ω.2) g a) ω.1)
      = σ2 / Fintype.card U * (1 / (nT : ℝ) + 1 / ((Fintype.card U : ℝ) - nT))
          * (balancedDesign (C := U) nT hn).E (fun d => ∑ k, g k d ^ 2)
        + (balancedDesign (C := U) nT hn).Var (dim id (spillOutcome mbar g a)) := by
  have hid : ∀ c : U, (univ.filter fun i => id i = c).card = 1 := fun c => by
    simp [Finset.filter_eq']
  rw [var_dim_spill_dense_balanced id 1 nT hid one_pos hn h0 h1 DM M mbar σ2 g a hmean hcov hvar]
  simp only [Nat.cast_one, one_mul]
  rfl

/-- The [adjacency indicator](goal) of [a graph](hyp:G): `1` if `k` is a neighbor of `i`. -/
noncomputable def adjW (G : Graph U) (i k : U) : ℝ := if k ∈ G.N i then 1 else 0

omit [Fintype C] [DecidableEq C] in
/-- **Target 3b, a sparse graph.** With [weight variance `v` on each edge of a graph](hyp:G,v)
and `0` off it, [`hetVar = v ∑ₖ gₖ² ∑_{i ∈ N(k)} cᵢ²`](goal): each source's message is weighted by
the difference-in-means weights of its own neighbors. -/
theorem hetVar_graph (G : Graph U) (v : ℝ) (g : U → (U → Bool) → ℝ) (z : C → Bool) :
    hetVar clus (fun i k => v * adjW G i k) g z
      = v * ∑ k, g k (lift clus z) ^ 2 * ∑ i ∈ G.N k, dimWeight clus z i ^ 2 := by
  unfold hetVar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hN : ∑ i, dimWeight clus z i ^ 2 * (v * adjW G i k)
      = v * ∑ i ∈ G.N k, dimWeight clus z i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun i => k ∈ G.N i)]
    have hf : univ.filter (fun i => k ∈ G.N i) = G.N k := by
      ext i; simp [G.symm k i]
    rw [hf, Finset.sum_eq_zero (s := univ.filter fun i => k ∉ G.N i) fun i hi => by
      simp [adjW, (Finset.mem_filter.mp hi).2], add_zero]
    exact Finset.sum_congr rfl fun i hi => by
      simp [adjW, (G.symm i k).mpr hi]; ring
  rw [hN]
  ring

omit [Fintype C] [DecidableEq C] in
/-- **Target 3b with arm counts.** With [both arms nonempty](hyp:hz), [`hetVar = v ∑ₖ gₖ²
(T_k/n_T² + C_k/n_C²)`](goal), where `T_k` and `C_k` count `k`'s treated and control
neighbors. The term depends on each source's neighborhood composition, hence on the clustering. -/
theorem hetVar_graph_arms (G : Graph U) (v : ℝ) (g : U → (U → Bool) → ℝ) (z : C → Bool)
    (hz : BothArms clus z) :
    hetVar clus (fun i k => v * adjW G i k) g z
      = v * ∑ k, g k (lift clus z) ^ 2
          * ((∑ i ∈ G.N k, unitTreatInd clus i z) / nTreated clus z ^ 2
            + (∑ i ∈ G.N k, (1 - unitTreatInd clus i z)) / nControl clus z ^ 2) := by
  rw [hetVar_graph]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => dimWeight_sq clus z hz i

end Special

/-! ### Balanced cluster randomization on a graph: where the clustering enters -/

section Balanced

variable (clus : U → C)

/-- [Messages that depend on the sender's own arm](goal): [`g₁ₖ`](hyp:g1) if `k` is treated,
[`g₀ₖ`](hyp:g0) if not. -/
noncomputable def ownMsg (g1 g0 : U → ℝ) : U → (U → Bool) → ℝ :=
  fun k d => if d k then g1 k else g0 k

/-- Under the balanced design treating [`n₁`](hyp:n₁) of the `K` clusters of [a
clustering](hyp:clus), [the probability that units `k` and `i` are both treated](goal)
(hyp:k,i): `n₁/K` in the same cluster, `n₁(n₁ − 1)/(K(K − 1))` otherwise (`E_pair_balanced`). -/
noncomputable def coTreat (n₁ : ℕ) (k i : U) : ℝ :=
  if clus i = clus k then (n₁ : ℝ) / Fintype.card C
  else ((n₁ : ℝ) * ((n₁ : ℝ) - 1)) / ((Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1))

/-- The [expected contribution of one edge](goal) to `hetVar / v`, for [arm sizes](hyp:nT,nC),
[treatment probability](hyp:q), [co-treatment probability](hyp:π) and [the sender's two
messages](hyp:g1,g0). -/
noncomputable def edgeTerm (nT nC q π g1 g0 : ℝ) : ℝ :=
  g1 ^ 2 * (π / nT ^ 2 + (q - π) / nC ^ 2)
    + g0 ^ 2 * ((q - π) / nT ^ 2 + (1 - 2 * q + π) / nC ^ 2)

omit [Fintype U] [DecidableEq U] in
/-- Expectations under the balanced design depend only on the assignments it can draw:
[`E X = E Y`](goal) if [`X` and `Y` agree on every set of `n₁` treated clusters](hyp:h). -/
lemma balanced_E_congr (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C) {X Y : (C → Bool) → ℝ}
    (h : ∀ S : {S : Finset C // S.card = n₁},
      X (fun c => decide (c ∈ S.val)) = Y (fun c => decide (c ∈ S.val))) :
    (balancedDesign (C := C) n₁ hn).E X = (balancedDesign (C := C) n₁ hn).E Y := by
  rw [balancedDesign, Statistics.DesignBased.E_crdOn, Statistics.DesignBased.E_crdOn]
  exact FiniteDesign.E_congr _ h

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma ownMsg_sq (g1 g0 : U → ℝ) (k : U) (z : C → Bool) :
    ownMsg g1 g0 k (lift clus z) ^ 2
      = g1 k ^ 2 * unitTreatInd clus k z + g0 k ^ 2 * (1 - unitTreatInd clus k z) := by
  unfold ownMsg lift unitTreatInd treatInd
  by_cases h : z (clus k) = true <;> simp [h]

/-- **Target 3c.** Under [the balanced design](hyp:hn) treating [`n₁` of the `K`
clusters](hyp:h0,h1), [all of the same positive size `m`](hyp:hsize,hm), with [weight variance `v`
on each edge of a graph](hyp:G,v) and [messages that depend on the sender's own
arm](hyp:g1,g0), [the expected `hetVar` is `v ∑ₖ ∑_{i ∈ N(k)} edgeTerm(n_T, n_C, n₁/K, π_ki, g₁ₖ,
g₀ₖ)`](goal), with `n_T = m n₁`, `n_C = m (K − n₁)` and `π_ki` the co-treatment probability. -/
theorem E_hetVar_graph_balanced (G : Graph U) (msz n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = msz) (hm : 0 < msz)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (v : ℝ)
    (g1 g0 : U → ℝ) :
    (balancedDesign (C := C) n₁ hn).E (hetVar clus (fun i k => v * adjW G i k) (ownMsg g1 g0))
      = v * ∑ k, ∑ i ∈ G.N k,
          edgeTerm ((msz : ℝ) * n₁) ((msz : ℝ) * (Fintype.card C - n₁))
            ((n₁ : ℝ) / Fintype.card C) (coTreat clus n₁ k i) (g1 k) (g0 k) := by
  let F : (C → Bool) → ℝ := fun z => v * ∑ k, ∑ i ∈ G.N k,
            ((g1 k ^ 2 - g0 k ^ 2)
                * (1 / ((msz : ℝ) * n₁) ^ 2 - 1 / ((msz : ℝ) * (Fintype.card C - n₁)) ^ 2)
                * (unitTreatInd clus k z * unitTreatInd clus i z)
              + (g1 k ^ 2 - g0 k ^ 2) / ((msz : ℝ) * (Fintype.card C - n₁)) ^ 2
                * unitTreatInd clus k z
              + g0 k ^ 2
                * (1 / ((msz : ℝ) * n₁) ^ 2 - 1 / ((msz : ℝ) * (Fintype.card C - n₁)) ^ 2)
                * unitTreatInd clus i z
              + g0 k ^ 2 / ((msz : ℝ) * (Fintype.card C - n₁)) ^ 2)
  have hpt : ∀ S : {S : Finset C // S.card = n₁},
      hetVar clus (fun i k => v * adjW G i k) (ownMsg g1 g0) (fun c => decide (c ∈ S.val))
        = F (fun c => decide (c ∈ S.val)) := fun S => by
    dsimp only [F]
    obtain ⟨hT, hC⟩ := arms_balanced clus msz n₁ hsize (S := S)
    have hz := bothArms_of_card clus msz n₁ hsize hm h0 h1 _ (card_filter_decide_mem S)
    rw [hetVar_graph]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dimWeight_sq clus _ hz, hT, hC, ownMsg_sq]
    ring
  rw [balanced_E_congr n₁ hn hpt]
  simp only [F, FiniteDesign.E_const_mul, FiniteDesign.E_sum, FiniteDesign.E_add,
    FiniteDesign.E_const, E_pair_balanced clus n₁ hn, E_unitTreatInd_balanced clus n₁ hn]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  unfold edgeTerm coTreat
  ring

/-- `edgeTerm` is affine in the co-treatment probability: [raising `π` by `π − π'` changes it by
`(π − π')(g₁² − g₀²)(1/n_T² − 1/n_C²)`](goal), for [any arm sizes, treatment probability and
messages](hyp:nT,nC,q,g1,g0). -/
lemma edgeTerm_sub (nT nC q π π' g1 g0 : ℝ) :
    edgeTerm nT nC q π g1 g0 - edgeTerm nT nC q π' g1 g0
      = (π - π') * (g1 ^ 2 - g0 ^ 2) * (1 / nT ^ 2 - 1 / nC ^ 2) := by
  unfold edgeTerm; ring

/-- **Where the clustering enters.** Under the hypotheses of `E_hetVar_graph_balanced`, [the
expected `hetVar` is its value with every edge cut, plus `v γ (1/n_T² − 1/n_C²)
∑ₖ (g₁ₖ² − g₀ₖ²)·(within-cluster neighbors of k)`](goal), with `γ = n₁(K − n₁)/(K(K − 1))`. -/
theorem E_hetVar_graph_balanced_split (G : Graph U) (msz n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = msz) (hm : 0 < msz)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (v : ℝ)
    (g1 g0 : U → ℝ) :
    (balancedDesign (C := C) n₁ hn).E (hetVar clus (fun i k => v * adjW G i k) (ownMsg g1 g0))
      = v * ∑ k, ((G.N k).card : ℝ)
          * edgeTerm ((msz : ℝ) * n₁) ((msz : ℝ) * (Fintype.card C - n₁))
            ((n₁ : ℝ) / Fintype.card C)
            (((n₁ : ℝ) * ((n₁ : ℝ) - 1)) / ((Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1)))
            (g1 k) (g0 k)
        + v * ((n₁ : ℝ) * ((Fintype.card C : ℝ) - n₁)
              / ((Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1)))
            * (1 / ((msz : ℝ) * n₁) ^ 2 - 1 / ((msz : ℝ) * (Fintype.card C - n₁)) ^ 2)
            * ∑ k, (g1 k ^ 2 - g0 k ^ 2) * (((G.N k).card : ℝ) - G.cut clus k) := by
  rw [E_hetVar_graph_balanced clus G msz n₁ hsize hm hn h0 h1 v g1 g0]
  have hK1 : (1 : ℝ) < Fintype.card C := by
    have : (n₁ : ℝ) < Fintype.card C := by exact_mod_cast h1
    have : (1 : ℝ) ≤ n₁ := by exact_mod_cast h0
    linarith
  set K : ℝ := (Fintype.card C : ℝ)
  set nT : ℝ := (msz : ℝ) * n₁
  set nC : ℝ := (msz : ℝ) * (K - n₁)
  set q : ℝ := (n₁ : ℝ) / K
  set πc : ℝ := ((n₁ : ℝ) * ((n₁ : ℝ) - 1)) / (K * (K - 1))
  have hK0 : K ≠ 0 := by linarith
  have hK1' : K - 1 ≠ 0 := by linarith
  have hsame : q - πc = (n₁ : ℝ) * (K - n₁) / (K * (K - 1)) := by
    simp only [q, πc]
    field_simp
    ring
  have hk : ∀ k, ∑ i ∈ G.N k, edgeTerm nT nC q (coTreat clus n₁ k i) (g1 k) (g0 k)
      = ((G.N k).card : ℝ) * edgeTerm nT nC q πc (g1 k) (g0 k)
        + (n₁ : ℝ) * (K - n₁) / (K * (K - 1)) * (1 / nT ^ 2 - 1 / nC ^ 2)
          * ((g1 k ^ 2 - g0 k ^ 2) * (((G.N k).card : ℝ) - G.cut clus k)) := fun k => by
    have hite : ∀ i, edgeTerm nT nC q (coTreat clus n₁ k i) (g1 k) (g0 k)
        = if clus i = clus k then edgeTerm nT nC q q (g1 k) (g0 k)
          else edgeTerm nT nC q πc (g1 k) (g0 k) := fun i => by
      unfold coTreat; split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun i _ => hite i, sum_same_cluster G clus k]
    have := edgeTerm_sub nT nC q q πc (g1 k) (g0 k)
    rw [hsame] at this
    linear_combination (((G.N k).card : ℝ) - G.cut clus k) * this
  simp only [hk, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Equal arms: the clustering does not matter.** Under the hypotheses of
`E_hetVar_graph_balanced` with [`K = 2 n₁`](hyp:hhalf), [the expected `hetVar` is
`v ∑ₖ |N(k)| (g₁ₖ² + g₀ₖ²)/(2 n_T²)`](goal), the same for every clustering into clusters of
size `m`. -/
theorem E_hetVar_graph_balanced_half (G : Graph U) (msz n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = msz) (hm : 0 < msz)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (hhalf : Fintype.card C = 2 * n₁) (v : ℝ)
    (g1 g0 : U → ℝ) :
    (balancedDesign (C := C) n₁ hn).E (hetVar clus (fun i k => v * adjW G i k) (ownMsg g1 g0))
      = v * ∑ k, ((G.N k).card : ℝ) * (g1 k ^ 2 + g0 k ^ 2) / (2 * ((msz : ℝ) * n₁) ^ 2) := by
  have h1 : n₁ < Fintype.card C := by omega
  rw [E_hetVar_graph_balanced clus G msz n₁ hsize hm hn h0 h1 v g1 g0]
  have hK : (Fintype.card C : ℝ) = 2 * n₁ := by exact_mod_cast hhalf
  have hn0 : (n₁ : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have hq : (n₁ : ℝ) / Fintype.card C = 1 / 2 := by rw [hK]; field_simp
  have hC : (msz : ℝ) * (Fintype.card C - n₁) = (msz : ℝ) * n₁ := by rw [hK]; ring
  rw [hq, hC]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun i _ => show edgeTerm ((msz : ℝ) * n₁) ((msz : ℝ) * n₁) (1 / 2)
      (coTreat clus n₁ k i) (g1 k) (g0 k) = (g1 k ^ 2 + g0 k ^ 2) / (2 * ((msz : ℝ) * n₁) ^ 2) by
    unfold edgeTerm; ring, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Arm-independent messages: the clustering does not matter.** Under the hypotheses of
`E_hetVar_graph_balanced` with [one message `g` for both arms](hyp:g), [the expected `hetVar` is
`(v/N)(1/n_T + 1/n_C) ∑ₖ |N(k)| gₖ²`](goal), the sparse analogue of the paper's
`(σ²/N)‖g‖²(1/n_T + 1/n_C)`. -/
theorem E_hetVar_graph_balanced_sameMsg (G : Graph U) (msz n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = msz) (hm : 0 < msz)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (v : ℝ) (g : U → ℝ) :
    (balancedDesign (C := C) n₁ hn).E (hetVar clus (fun i k => v * adjW G i k) (ownMsg g g))
      = v / Fintype.card U * (1 / ((msz : ℝ) * n₁) + 1 / ((msz : ℝ) * (Fintype.card C - n₁)))
          * ∑ k, ((G.N k).card : ℝ) * g k ^ 2 := by
  rw [E_hetVar_graph_balanced clus G msz n₁ hsize hm hn h0 h1 v g g,
    card_eq_of_card clus msz hsize]
  have hK : (n₁ : ℝ) < Fintype.card C := by exact_mod_cast h1
  have hn0 : (n₁ : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have hm0 : (msz : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hKn : (Fintype.card C : ℝ) - n₁ ≠ 0 := by linarith
  have hK0 : (Fintype.card C : ℝ) ≠ 0 := by linarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]
  have he : ∀ k i, edgeTerm ((msz : ℝ) * n₁) ((msz : ℝ) * (Fintype.card C - n₁))
      ((n₁ : ℝ) / Fintype.card C) (coTreat clus n₁ k i) (g k) (g k)
      = g k ^ 2 / ((msz : ℝ) * Fintype.card C)
          * (1 / ((msz : ℝ) * n₁) + 1 / ((msz : ℝ) * (Fintype.card C - n₁))) := fun k i => by
    unfold edgeTerm
    field_simp
    ring
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

end Balanced

/-! ### Reweighting: when the term can and cannot be removed -/

section Reweight

omit [DecidableEq U] in
/-- **No reweighting beats `r₀ (1/n_T + 1/n_C)`.** For [any unit-level assignment](hyp:d) and
[estimator weights](hyp:w) whose [treated weights sum to `1`](hyp:hT) and [control weights to
`−1`](hyp:hC), if [every unit's `rᵢ = ∑ₖ gₖ² s²ᵢₖ` is at least `r₀ ≥ 0`](hyp:hr₀,hr), then [the
inflation `∑ₖ gₖ² ∑ᵢ wᵢ² s²ᵢₖ` (`var_linEst_spill`) is at least `r₀ (1/n_T + 1/n_C)`](goal). -/
theorem reweight_hetVar_ge (s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (d : U → Bool)
    (w : U → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀) (hr : ∀ i, r₀ ≤ ∑ k, g k d ^ 2 * s2 i k)
    (hT : ∑ i ∈ univ.filter (fun i => d i = true), w i = 1)
    (hC : ∑ i ∈ univ.filter (fun i => d i = false), w i = -1) :
    r₀ * (1 / ((univ.filter (fun i => d i = true)).card : ℝ)
        + 1 / ((univ.filter (fun i => d i = false)).card : ℝ))
      ≤ ∑ k, g k d ^ 2 * ∑ i, w i ^ 2 * s2 i k := by
  set T := univ.filter (fun i => d i = true)
  set Cs := univ.filter (fun i => d i = false)
  have hswap : ∑ k, g k d ^ 2 * ∑ i, w i ^ 2 * s2 i k
      = ∑ i, w i ^ 2 * ∑ k, g k d ^ 2 * s2 i k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hlow : r₀ * ∑ i, w i ^ 2 ≤ ∑ i, w i ^ 2 * ∑ k, g k d ^ 2 * s2 i k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have hsplit : ∑ i, w i ^ 2 = ∑ i ∈ T, w i ^ 2 + ∑ i ∈ Cs, w i ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => d i = true)]
    congr 1
  -- Cauchy–Schwarz in each arm
  have harm : ∀ (s : Finset U) (c : ℝ), c ^ 2 = 1 → ∑ i ∈ s, w i = c →
      1 / (s.card : ℝ) ≤ ∑ i ∈ s, w i ^ 2 := fun s c hc hs => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [hs, hc] at hcs
    have hpos : (0 : ℝ) < s.card := by
      rcases Nat.eq_zero_or_pos s.card with h | h
      · rw [h, Nat.cast_zero, zero_mul] at hcs; linarith
      · exact_mod_cast h
    rw [div_le_iff₀ hpos]
    linarith
  have hT' := harm T 1 (by norm_num) hT
  have hC' := harm Cs (-1) (by norm_num) hC
  rw [hswap]
  calc r₀ * (1 / (T.card : ℝ) + 1 / (Cs.card : ℝ))
      ≤ r₀ * ∑ i, w i ^ 2 := by
        rw [hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) hr₀
    _ ≤ _ := hlow

variable (clus : U → C)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **The difference in means is the best reweighting when `rᵢ` is constant.** If [every unit's
`rᵢ = ∑ₖ gₖ² s²ᵢₖ` equals `r₀ ≥ 0`](hyp:hr₀,hr) (the dense model has `r₀ = (σ²/N)‖g‖²`) and
[both arms are nonempty](hyp:hz), then [no linear estimator whose treated weights sum to `1` and
control weights to `−1` has smaller inflation than the difference in means](goal). -/
theorem hetVar_le_reweight (s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (z : C → Bool)
    (hz : BothArms clus z) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hr : ∀ i, ∑ k, g k (lift clus z) ^ 2 * s2 i k = r₀) (w : U → ℝ)
    (hT : ∑ i ∈ univ.filter (fun i => lift clus z i = true), w i = 1)
    (hC : ∑ i ∈ univ.filter (fun i => lift clus z i = false), w i = -1) :
    hetVar clus s2 g z ≤ ∑ k, g k (lift clus z) ^ 2 * ∑ i, w i ^ 2 * s2 i k := by
  rw [hetVar_of_rowConst clus s2 g z hz r₀ hr, nTreated_eq_card, nControl_eq_card]
  exact reweight_hetVar_ge s2 g (lift clus z) w r₀ hr₀ (fun i => (hr i).ge) hT hC

/-- The graph of `reweight_sparse_removes`: four units, one edge `{2, 3}`; units `0` and `1` are
isolated. -/
def sparseG : Graph (Fin 4) where
  N i := if i = 2 then {3} else if i = 3 then {2} else ∅
  symm := by decide
  irrefl := by decide

/-- **On a sparse graph a reweighting can remove the term.** On [the graph with one edge
`{2, 3}`](hyp:sparseG), edge weight variance `1`, messages `1`, and units `0, 2` treated and `1, 3`
in control, [the difference in means has `hetVar = 1/2`, while the reweighting `w = (1, −1, 0, 0)`
(treated weights summing to `1`, control weights to `−1`) has inflation `0`](goal): it uses only
the isolated units, whose outcomes carry no random spillover. -/
theorem reweight_sparse_removes :
    let d : Fin 4 → Bool := ![true, false, true, false]
    let w : Fin 4 → ℝ := ![1, -1, 0, 0]
    hetVar id (fun i k => 1 * adjW sparseG i k) (fun _ _ => 1) d = 1 / 2 ∧
    ∑ i ∈ univ.filter (fun i => d i = true), w i = 1 ∧
    ∑ i ∈ univ.filter (fun i => d i = false), w i = -1 ∧
    ∑ k, (1 : ℝ) ^ 2 * ∑ i, w i ^ 2 * (1 * adjW sparseG i k) = 0 := by
  intro d w
  have hz : BothArms (id : Fin 4 → Fin 4) d := ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hd0 : d 0 = true := rfl
  have hd1 : d 1 = false := rfl
  have hd2 : d 2 = true := rfl
  have hd3 : d 3 = false := rfl
  have hT : nTreated (id : Fin 4 → Fin 4) d = 2 := by
    unfold nTreated; rw [Fin.sum_univ_four]
    simp only [unitTreatInd, treatInd, id, hd0, hd1, hd2, hd3]; norm_num
  have hC : nControl (id : Fin 4 → Fin 4) d = 2 := by
    unfold nControl; rw [Fin.sum_univ_four]
    simp only [unitTreatInd, treatInd, id, hd0, hd1, hd2, hd3]; norm_num
  have hw : ∀ i, dimWeight id d i ^ 2 = 1 / 4 := fun i => by
    rw [dimWeight_sq id d hz, hT, hC]
    rcases unitTreatInd_zero_or_one id i d with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hetVar
    simp only [hw]
    simp [Fin.sum_univ_four, adjW, sparseG]
    norm_num
  · simp [Finset.sum_filter, Fin.sum_univ_four, d, w]
  · simp [Finset.sum_filter, Fin.sum_univ_four, d, w]
  · simp [Fin.sum_univ_four, adjW, sparseG, w]

end Reweight

/-! ### The moment hypotheses are satisfiable for every mean and variance -/

section Witness

variable [DecidableEq κ]

/-- The [design of independent fair coins](goal), one per (receiver, source) pair. -/
noncomputable def twoPointDesign : FiniteDesign (U × κ → Bool) :=
  prodDesign fun _ => coinDesign (1 / 2) (by norm_num) (by norm_num)

/-- [Two-point weights](goal) `Mᵢₖ = mᵢₖ ± √s²ᵢₖ`, from [means](hyp:m) and
[variances](hyp:s2). -/
noncomputable def twoPointWeights (m s2 : U → κ → ℝ) : (U × κ → Bool) → U → κ → ℝ :=
  fun ξ i k => m i k + Real.sqrt (s2 i k) * (if ξ (i, k) then 1 else -1)

/-- **Non-vacuity.** For [any means](hyp:m) and [nonnegative variances](hyp:hs2), [independent
two-point weights have means `m`, zero covariance between distinct entries, and variances
`s²`](goal): every hypothesis of `var_dim_spill` holds. -/
theorem twoPoint_moments (m s2 : U → κ → ℝ) (hs2 : ∀ i k, 0 ≤ s2 i k) :
    (∀ i k, (twoPointDesign (U := U) (κ := κ)).E (fun ξ => twoPointWeights m s2 ξ i k) = m i k) ∧
    (∀ i k i' k', (i, k) ≠ (i', k') →
      (twoPointDesign (U := U) (κ := κ)).Cov (fun ξ => twoPointWeights m s2 ξ i k)
        (fun ξ => twoPointWeights m s2 ξ i' k') = 0) ∧
    (∀ i k, (twoPointDesign (U := U) (κ := κ)).Var (fun ξ => twoPointWeights m s2 ξ i k)
      = s2 i k) := by
  let f : U → κ → Bool → ℝ := fun i k b => m i k + Real.sqrt (s2 i k) * (if b then 1 else -1)
  have hf : ∀ i k, (fun ξ : U × κ → Bool => twoPointWeights m s2 ξ i k)
      = fun ξ => f i k (ξ (i, k)) := fun i k => rfl
  refine ⟨fun i k => ?_, fun i k i' k' h => ?_, fun i k => ?_⟩
  · rw [hf, twoPointDesign, FiniteDesign.E_prod_apply, coinDesign_E]
    simp only [f]
    norm_num
    ring
  · rw [hf, hf, twoPointDesign]
    exact FiniteDesign.Cov_prod_apply_of_ne _ h _ _
  · rw [hf, twoPointDesign, FiniteDesign.Var_prod_apply, FiniteDesign.Var_eq, coinDesign_E,
      coinDesign_E]
    simp only [f]
    norm_num
    linear_combination Real.sq_sqrt (hs2 i k)

end Witness

end ExperimentLib
