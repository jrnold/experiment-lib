/-
The outcome recursion of Shirani, Luo, Overman, Xiong & Bayati (arXiv:2502.01106v2, eq. (3.2)) and
what the one-step results of `SpilloverHeterogeneity.lean` say about it.
-/
module

public import ExperimentLib.Papers.SpilloverHeterogeneity.SpilloverHeterogeneity
public import Mathlib.Topology.Algebra.Order.Field

/-! # The dynamic outcome model and the scope of the variance formulas

The paper's outcomes follow `Y_{t+1} = (A + B_t) g_t(Y_t, W_{t+1}, X) + h_t(Y_t, W_{t+1}, X) + ε_t`
(eq. (3.2)). Eqs. (4.6) and (4.7) give the variance that the random matrix adds to one unit's
outcome and to the difference in means at time `t + 1`. Here the treatments, the covariates, the
initial outcomes, and the observation noise are fixed, and the matrices are random.

## Main definitions

* `outcomePath`: the recursion (3.2).
* `popMean`: the population average of the outcomes under one treatment vector.

## Main results

* `var_networkNoise`: eq. (4.6) at any period whose messages do not depend on the matrix.
* `var_dim_outcomePath`: eq. (4.7) at any period whose messages and direct terms do not depend on
  the matrix; `var_dim_outcomePath_one` is the first period, where that always holds.
* `var_dim_carried`, `var_inflation_DM_counterexample`: with `h_t(y) = y` the noise of period 1 is
  carried into period 2, and (4.7) leaves it out: `9/2` against a printed `3/2`.
* `tendsto_unit_noise`, `tendsto_var_unit_spill`: the per-unit noise has a positive limit.
* `bias_dim_tte`, `bias_dim_tte_rowConst`: the bias for the contrast of any two treatment vectors.
* `var_dim_added`: the added variance is `E_z[hetVar]`, in which the mean weights do not appear.
* `dim_sub_common`, `var_dim_sub_common`: subtracting a term common to all units changes nothing.

## References

* S. Shirani, Y. Luo, W. Overman, R. Xiong, and M. Bayati, arXiv:2502.01106v2.
-/

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace SpilloverHeterogeneity

variable {U C Ξ κ X : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
  [Fintype Ξ] [Fintype κ]

/-! ### The outcome recursion -/

/-- **Eq. (3.2).** Outcomes at time `t`, from a fixed interference matrix `A`, time-dependent
matrices `B_t`, componentwise functions `g_t` and `h_t` of a unit's last outcome, its new treatment,
and its covariate, noise `ε_t`, initial outcomes `y0`, and treatments `w`. The treatments may take
values in any type `T`. -/
noncomputable def outcomePath {T : Type*} (A : U → U → ℝ) (B : ℕ → U → U → ℝ)
    (g h : ℕ → ℝ → T → X → ℝ) (x : U → X) (ε : ℕ → U → ℝ) (y0 : U → ℝ) (w : ℕ → U → T) :
    ℕ → U → ℝ
  | 0 => y0
  | t + 1 => fun i =>
      ∑ j, (A i j + B t i j) * g t (outcomePath A B g h x ε y0 w t j) (w (t + 1) j) (x j)
        + h t (outcomePath A B g h x ε y0 w t i) (w (t + 1) i) (x i) + ε t i

omit [DecidableEq U] in
/-- One period of the recursion is `spillOutcome` with weights `A + B_t`, the realized messages
`g_t(Y_t, W_{t+1}, X)`, and fixed part `h_t(Y_t, W_{t+1}, X) + ε_t`. -/
theorem outcomePath_succ (A : U → U → ℝ) (B : ℕ → U → U → ℝ) (g h : ℕ → ℝ → Bool → X → ℝ)
    (x : U → X) (ε : ℕ → U → ℝ) (y0 : U → ℝ) (w : ℕ → U → Bool) (t : ℕ) (i : U) :
    outcomePath A B g h x ε y0 w (t + 1) i
      = spillOutcome (fun i j => A i j + B t i j)
          (fun j _ => g t (outcomePath A B g h x ε y0 w t j) (w (t + 1) j) (x j))
          (fun i _ => h t (outcomePath A B g h x ε y0 w t i) (w (t + 1) i) (x i) + ε t i)
          i (w (t + 1)) := by
  simp only [outcomePath, spillOutcome, add_assoc]

/-! ### Per-unit noise, eq. (4.6) -/

/-- One unit's outcome has variance `∑ₖ gₖ(d)² s²ᵢₖ` over uncorrelated weights with variances
`s²`. -/
theorem var_unit_spill (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (s2 : U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = s2 i k) (i : U) (d : U → Bool) :
    DM.Var (fun ξ => spillOutcome (M ξ) g a i d) = ∑ k, g k d ^ 2 * s2 i k := by
  have h := var_linEst_spill DM M s2 g a hcov hvar (Pi.single i 1) d
  simpa [Pi.single_apply, ite_pow] using h

/-- **Eq. (4.6).** If the messages of period `t` are the same `G` for every draw of the matrices,
and the entries of `A + B_t` are uncorrelated with variance `σ²/N`, then unit `i`'s centred
spillover has variance `(σ²/N) ∑ⱼ Gⱼ²`. The centring constants `m` are arbitrary; the paper's are
the mean weights. The direct term `h_t` may depend on the matrices. -/
theorem var_networkNoise (DM : FiniteDesign Ξ) (A : Ξ → U → U → ℝ) (B : Ξ → ℕ → U → U → ℝ)
    (g h : ℕ → ℝ → Bool → X → ℝ) (x : U → X) (ε : ℕ → U → ℝ) (y0 : U → ℝ) (w : ℕ → U → Bool)
    (t : ℕ) (σ2 : ℝ) (m : U → U → ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => A ξ i k + B ξ t i k) (fun ξ => A ξ i' k' + B ξ t i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => A ξ i k + B ξ t i k) = σ2 / Fintype.card U)
    (G : U → ℝ)
    (hG : ∀ ξ j, g t (outcomePath (A ξ) (B ξ) g h x ε y0 w t j) (w (t + 1) j) (x j) = G j)
    (i : U) :
    DM.Var (fun ξ => ∑ j, (A ξ i j + B ξ t i j - m i j)
        * g t (outcomePath (A ξ) (B ξ) g h x ε y0 w t j) (w (t + 1) j) (x j))
      = σ2 / Fintype.card U * ∑ j, G j ^ 2 := by
  have key := var_unit_spill DM (fun ξ i k => A ξ i k + B ξ t i k)
    (fun _ _ => σ2 / Fintype.card U) (fun j _ => G j) (fun i _ => -∑ j, m i j * G j) hcov hvar i
    (w (t + 1))
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => mul_comm _ (G j ^ 2), ← key]
  refine DM.Var_congr fun ξ => ?_
  simp only [hG, spillOutcome, sub_mul, Finset.sum_sub_distrib]
  ring

/-! ### The difference in means, eq. (4.7) -/

omit [DecidableEq U] in
/-- **Eq. (4.7).** If the messages and the direct terms of period `t` are the same `G` and `a` for
every draw of the matrices, the entries of `A + B_t` are uncorrelated with variance `σ²/N`, and both
arms of `W_{t+1}` are nonempty, then the difference in means at time `t + 1` has variance
`(σ²/N) ‖G‖² (1/n_T + 1/n_C)` over the matrices. -/
theorem var_dim_outcomePath (DM : FiniteDesign Ξ) (A : Ξ → U → U → ℝ) (B : Ξ → ℕ → U → U → ℝ)
    (g h : ℕ → ℝ → Bool → X → ℝ) (x : U → X) (ε : ℕ → U → ℝ) (y0 : U → ℝ) (w : ℕ → U → Bool)
    (t : ℕ) (σ2 : ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => A ξ i k + B ξ t i k) (fun ξ => A ξ i' k' + B ξ t i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => A ξ i k + B ξ t i k) = σ2 / Fintype.card U)
    (G a : U → ℝ)
    (hG : ∀ ξ j, g t (outcomePath (A ξ) (B ξ) g h x ε y0 w t j) (w (t + 1) j) (x j) = G j)
    (ha : ∀ ξ i, h t (outcomePath (A ξ) (B ξ) g h x ε y0 w t i) (w (t + 1) i) (x i) = a i)
    (hz : BothArms (id : U → U) (w (t + 1))) :
    DM.Var (fun ξ => dim (id : U → U)
        (fun i _ => outcomePath (A ξ) (B ξ) g h x ε y0 w (t + 1) i) (w (t + 1)))
      = σ2 / Fintype.card U * (∑ j, G j ^ 2)
          * (1 / nTreated (id : U → U) (w (t + 1)) + 1 / nControl (id : U → U) (w (t + 1))) := by
  have hform : ∀ ξ, (fun (i : U) (_ : U → Bool) => outcomePath (A ξ) (B ξ) g h x ε y0 w (t + 1) i)
      = spillOutcome (fun i k => A ξ i k + B ξ t i k) (fun j _ => G j)
          (fun i _ => a i + ε t i) := fun ξ => by
    funext i d
    rw [outcomePath_succ]
    simp only [spillOutcome, hG, ha]
  simp only [hform]
  rw [var_dim_spill_cond (id : U → U) DM (fun ξ i k => A ξ i k + B ξ t i k)
    (fun _ _ => σ2 / Fintype.card U) (fun j _ => G j) (fun i _ => a i + ε t i) hcov hvar,
    hetVar_dense (id : U → U) σ2 (fun j _ => G j) _ hz]

omit [DecidableEq U] in
/-- **Eq. (4.7) at the first period**, with no condition on `g_0` and `h_0`: they see only the
initial outcomes, which do not depend on the matrices. -/
theorem var_dim_outcomePath_one (DM : FiniteDesign Ξ) (A : Ξ → U → U → ℝ)
    (B : Ξ → ℕ → U → U → ℝ) (g h : ℕ → ℝ → Bool → X → ℝ) (x : U → X) (ε : ℕ → U → ℝ)
    (y0 : U → ℝ) (w : ℕ → U → Bool) (σ2 : ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => A ξ i k + B ξ 0 i k) (fun ξ => A ξ i' k' + B ξ 0 i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => A ξ i k + B ξ 0 i k) = σ2 / Fintype.card U)
    (hz : BothArms (id : U → U) (w 1)) :
    DM.Var (fun ξ => dim (id : U → U)
        (fun i _ => outcomePath (A ξ) (B ξ) g h x ε y0 w 1 i) (w 1))
      = σ2 / Fintype.card U * (∑ j, g 0 (y0 j) (w 1 j) (x j) ^ 2)
          * (1 / nTreated (id : U → U) (w 1) + 1 / nControl (id : U → U) (w 1)) :=
  var_dim_outcomePath DM A B g h x ε y0 w 0 σ2 hcov hvar (fun j => g 0 (y0 j) (w 1 j) (x j))
    (fun i => h 0 (y0 i) (w 1 i) (x i)) (fun _ _ => rfl) (fun _ _ => rfl) hz

/-! ### Later periods: noise carried through the direct term -/

/-- The treatment indicator, as the message `g_t(y, w, x) = w`. -/
def treatMsg : ℕ → ℝ → Bool → Unit → ℝ := fun _ _ b _ => if b then 1 else 0

/-- Full carryover, the direct term `h_t(y, w, x) = y`. -/
def carryOver : ℕ → ℝ → Bool → Unit → ℝ := fun _ y _ _ => y

omit [DecidableEq U] in
/-- **The variance at time 2 with full carryover.** With a persistent matrix, messages
`g_t = W_{t+1}`, direct term `h_t = Y_t`, `Y_0 = 0`, and no observation noise,
`Y_2 = A (W_1 + W_2)`, so the difference in means has variance
`(σ²/N) ‖W_1 + W_2‖² (1/n_T + 1/n_C)`. Eq. (4.7) has `‖W_2‖²` in place of `‖W_1 + W_2‖²`. -/
theorem var_dim_carried (DM : FiniteDesign Ξ) (A : Ξ → U → U → ℝ) (w : ℕ → U → Bool) (σ2 : ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => A ξ i k) (fun ξ => A ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => A ξ i k) = σ2 / Fintype.card U)
    (hz : BothArms (id : U → U) (w 2)) :
    DM.Var (fun ξ => dim (id : U → U)
        (fun i _ => outcomePath (A ξ) (fun _ _ _ => 0) treatMsg carryOver (fun _ => ())
          (fun _ _ => 0) (fun _ => 0) w 2 i) (w 2))
      = σ2 / Fintype.card U
          * (∑ j, ((if w 1 j then (1 : ℝ) else 0) + (if w 2 j then 1 else 0)) ^ 2)
          * (1 / nTreated (id : U → U) (w 2) + 1 / nControl (id : U → U) (w 2)) := by
  have hform : ∀ ξ, (fun (i : U) (_ : U → Bool) => outcomePath (A ξ) (fun _ _ _ => 0) treatMsg
        carryOver (fun _ => ()) (fun _ _ => 0) (fun _ => 0) w 2 i)
      = spillOutcome (A ξ)
          (fun j _ => (if w 1 j then (1 : ℝ) else 0) + (if w 2 j then 1 else 0))
          (fun _ _ => 0) := fun ξ => by
    funext i d
    simp only [outcomePath, spillOutcome, treatMsg, carryOver, add_zero, mul_add,
      Finset.sum_add_distrib]
    exact add_comm _ _
  simp only [hform]
  rw [var_dim_spill_cond (id : U → U) DM A (fun _ _ => σ2 / Fintype.card U) _ _ hcov hvar,
    hetVar_dense (id : U → U) σ2 _ _ hz]

omit [DecidableEq U] in
/-- With the same treatments in both periods the variance is four times eq. (4.7), for every
population size, so the gap does not close as `N` grows. -/
theorem var_dim_carried_const (DM : FiniteDesign Ξ) (A : Ξ → U → U → ℝ) (w : ℕ → U → Bool)
    (σ2 : ℝ)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => A ξ i k) (fun ξ => A ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => A ξ i k) = σ2 / Fintype.card U)
    (hz : BothArms (id : U → U) (w 2)) (hw : w 1 = w 2) :
    DM.Var (fun ξ => dim (id : U → U)
        (fun i _ => outcomePath (A ξ) (fun _ _ _ => 0) treatMsg carryOver (fun _ => ())
          (fun _ _ => 0) (fun _ => 0) w 2 i) (w 2))
      = 4 * (σ2 / Fintype.card U * (∑ j, (if w 2 j then (1 : ℝ) else 0) ^ 2)
          * (1 / nTreated (id : U → U) (w 2) + 1 / nControl (id : U → U) (w 2))) := by
  rw [var_dim_carried DM A w σ2 hcov hvar hz, hw]
  have : ∀ j, ((if w 2 j then (1 : ℝ) else 0) + (if w 2 j then 1 else 0)) ^ 2
      = 4 * (if w 2 j then (1 : ℝ) else 0) ^ 2 := fun j => by ring
  simp only [this, ← Finset.mul_sum]
  ring

/-- The treatments of the counterexample: units 0 and 1 at time 1, units 0 and 2 at time 2. -/
def exW : ℕ → Fin 4 → Bool := fun t => if t = 1 then ![true, true, false, false]
  else ![true, false, true, false]

/-- **Eq. (4.7) fails at `t = 1`.** Four units, a persistent matrix with independent mean-zero
two-point entries of variance `σ²/N = 3/4`, `g_t = W_{t+1}`, `h_t = Y_t`, `Y_0 = 0`, and no
observation noise. The difference in means at time 2 has variance `9/2`; the printed formula
gives `3/2`. Only the first two moments of the entries matter, so Gaussian entries give the same
two numbers. -/
theorem var_inflation_DM_counterexample :
    (twoPointDesign (U := Fin 4) (κ := Fin 4)).Var (fun ξ => dim (id : Fin 4 → Fin 4)
        (fun i _ => outcomePath (twoPointWeights (fun _ _ => 0) (fun _ _ => 3 / 4) ξ)
          (fun _ _ _ => 0) treatMsg carryOver (fun _ => ()) (fun _ _ => 0) (fun _ => 0) exW 2 i)
        (exW 2)) = 9 / 2 ∧
      (3 : ℝ) / Fintype.card (Fin 4) * (∑ j, (if exW 2 j then (1 : ℝ) else 0) ^ 2)
          * (1 / nTreated (id : Fin 4 → Fin 4) (exW 2) + 1 / nControl (id : Fin 4 → Fin 4) (exW 2))
        = 3 / 2 := by
  obtain ⟨-, hcov, hvar⟩ := twoPoint_moments (U := Fin 4) (κ := Fin 4) (fun _ _ => 0)
    (fun _ _ => 3 / 4) (fun _ _ => by norm_num)
  have hz : BothArms (id : Fin 4 → Fin 4) (exW 2) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  have hT : nTreated (id : Fin 4 → Fin 4) (exW 2) = 2 := by
    rw [nTreated, Fin.sum_univ_four]
    norm_num [unitTreatInd, treatInd, exW]
  have hC : nControl (id : Fin 4 → Fin 4) (exW 2) = 2 := by
    rw [nControl, Fin.sum_univ_four]
    norm_num [unitTreatInd, treatInd, exW]
  constructor
  · rw [var_dim_carried _ _ exW 3 hcov (fun i k => by rw [hvar]; norm_num) hz, hT, hC,
      Fin.sum_univ_four]
    norm_num [exW]
  · rw [hT, hC, Fin.sum_univ_four]
    norm_num [exW]

/-! ### The per-unit noise does not vanish -/

/-- **The term in eq. (4.6) does not vanish.** If `σ² > 0` and the average squared message
`‖G‖²/N` tends to `c > 0`, then `(σ²/N) ‖G‖²` tends to `σ² c > 0`, and so not to zero. -/
theorem tendsto_unit_noise {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, V n → ℝ) (σ2 c : ℝ)
    (hσ : 0 < σ2) (hc : 0 < c)
    (hG : Tendsto (fun n => (∑ k, G n k ^ 2) / Fintype.card (V n)) atTop (𝓝 c)) :
    Tendsto (fun n => σ2 / Fintype.card (V n) * ∑ k, G n k ^ 2) atTop (𝓝 (σ2 * c)) ∧
      0 < σ2 * c ∧
      ¬ Tendsto (fun n => σ2 / Fintype.card (V n) * ∑ k, G n k ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n => σ2 / Fintype.card (V n) * ∑ k, G n k ^ 2) atTop (𝓝 (σ2 * c)) := by
    refine (hG.const_mul σ2).congr fun n => ?_
    ring
  have hpos : 0 < σ2 * c := mul_pos hσ hc
  exact ⟨h, hpos, fun h0 => hpos.ne (tendsto_nhds_unique h0 h)⟩

/-- One unit's outcome variance over the weights at one step tends to `σ² c`, when the weights are
uncorrelated with variance `σ²/N` and the average squared message tends to `c`. -/
theorem tendsto_var_unit_spill {V Θ : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (Θ n)] (DM : ∀ n, FiniteDesign (Θ n)) (M : ∀ n, Θ n → V n → V n → ℝ)
    (g : ∀ n, V n → (V n → Bool) → ℝ) (a : ∀ n, V n → (V n → Bool) → ℝ) (σ2 c : ℝ)
    (hσ : 0 < σ2) (hc : 0 < c)
    (hcov : ∀ n i k i' k', (i, k) ≠ (i', k') →
      (DM n).Cov (fun ξ => M n ξ i k) (fun ξ => M n ξ i' k') = 0)
    (hvar : ∀ n i k, (DM n).Var (fun ξ => M n ξ i k) = σ2 / Fintype.card (V n))
    (i : ∀ n, V n) (d : ∀ n, V n → Bool)
    (hG : Tendsto (fun n => (∑ k, g n k (d n) ^ 2) / Fintype.card (V n)) atTop (𝓝 c)) :
    Tendsto (fun n => (DM n).Var (fun ξ => spillOutcome (M n ξ) (g n) (a n) (i n) (d n))) atTop
      (𝓝 (σ2 * c)) := by
  refine (tendsto_unit_noise (fun n k => g n k (d n)) σ2 c hσ hc hG).1.congr fun n => ?_
  rw [var_unit_spill (DM n) (M n) (fun _ _ => σ2 / Fintype.card (V n)) (g n) (a n) (hcov n)
    (hvar n), ← Finset.sum_mul, mul_comm]

/-! ### Bias, added variance, and subtraction of the mean spillover -/

/-- The population average of the outcomes under a treatment vector `d`. -/
noncomputable def popMean (μ : U → (U → Bool) → ℝ) (d : U → Bool) : ℝ :=
  (∑ i, μ i d) / Fintype.card U

omit [DecidableEq U] in
/-- The average outcome has expectation equal to its value under the mean weights. -/
lemma E_popMean_spill (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (m : U → κ → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k) (d : U → Bool) :
    DM.E (fun ξ => popMean (spillOutcome (M ξ) g a) d) = popMean (spillOutcome m g a) d := by
  simp only [popMean, div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => E_spillOutcome DM M m g a hmean i d

omit [DecidableEq U] in
/-- **Bias for any contrast of two treatment vectors.** At one step the expected error of the
difference in means for `avg Y(d₂) − avg Y(d₁)` is its value under the mean weights; the weight
variances do not enter. -/
theorem bias_dim_tte (clus : U → C) (D : FiniteDesign (C → Bool)) (DM : FiniteDesign Ξ)
    (M : Ξ → U → κ → ℝ) (m : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k) (d₁ d₂ : U → Bool) :
    (mixDesign D (fun _ => DM)).E (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1
        - (popMean (spillOutcome (M ω.2) g a) d₂ - popMean (spillOutcome (M ω.2) g a) d₁))
      = D.E (dim clus (spillOutcome m g a))
        - (popMean (spillOutcome m g a) d₂ - popMean (spillOutcome m g a) d₁) := by
  rw [E_mixDesign]
  have hz : ∀ z, DM.E (fun ξ => dim clus (spillOutcome (M ξ) g a) z
        - (popMean (spillOutcome (M ξ) g a) d₂ - popMean (spillOutcome (M ξ) g a) d₁))
      = dim clus (spillOutcome m g a) z
        - (popMean (spillOutcome m g a) d₂ - popMean (spillOutcome m g a) d₁) := fun z => by
    rw [FiniteDesign.E_sub, FiniteDesign.E_sub, E_dim_spill_cond clus DM M m g a hmean,
      E_popMean_spill DM M m g a hmean, E_popMean_spill DM M m g a hmean]
  rw [D.E_congr hz, FiniteDesign.E_sub, FiniteDesign.E_const]

omit [DecidableEq U] in
/-- **The price of ignoring `μ Ḡ`.** If the mean spillover is the same `b(d)` for every unit (the
paper's `μ^{ij} ≡ μ`, with `b = μ Ḡ`), the bias is that of the fixed parts minus the change
`b(d₂) − b(d₁)` in the mean spillover between the two treatment vectors. -/
theorem bias_dim_tte_rowConst [Nonempty U] (clus : U → C) (D : FiniteDesign (C → Bool))
    (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ) (m : U → κ → ℝ) (g : κ → (U → Bool) → ℝ)
    (a : U → (U → Bool) → ℝ) (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k)
    (b : (U → Bool) → ℝ) (hrow : ∀ i d, ∑ k, m i k * g k d = b d) (d₁ d₂ : U → Bool) :
    (mixDesign D (fun _ => DM)).E (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1
        - (popMean (spillOutcome (M ω.2) g a) d₂ - popMean (spillOutcome (M ω.2) g a) d₁))
      = D.E (dim clus a) - (popMean a d₂ - popMean a d₁) - (b d₂ - b d₁) := by
  have hN : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp : ∀ d, popMean (spillOutcome m g a) d = b d + popMean a d := fun d => by
    simp only [popMean, spillOutcome, hrow, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [bias_dim_tte clus D DM M m g a hmean, hp, hp,
    D.E_congr fun z => dim_spill_rowConstMean clus m g a b hrow z]
  ring

omit [DecidableEq U] in
/-- **The added variance.** At one step the variance that random weights add, over the variance
under the mean weights, is `E_z[hetVar]`. The mean weights `m` do not appear in it. -/
theorem var_dim_added (clus : U → C) (D : FiniteDesign (C → Bool)) (DM : FiniteDesign Ξ)
    (M : Ξ → U → κ → ℝ) (m s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = s2 i k) :
    (mixDesign D (fun _ => DM)).Var (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1)
        - D.Var (dim clus (spillOutcome m g a))
      = D.E (hetVar clus s2 g) := by
  rw [var_dim_spill clus D DM M m s2 g a hmean hcov hvar]
  ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- Subtracting the same amount from every unit's outcome leaves the difference in means
unchanged. -/
theorem dim_sub_common (clus : U → C) (μ : U → (U → Bool) → ℝ) (b : (U → Bool) → ℝ)
    (z : C → Bool) : dim clus (fun i d => μ i d - b d) z = dim clus μ z := by
  rw [← dim_add_common clus μ (fun d => -b d) z]
  congr 1
  funext i d
  ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Subtracting `μ Ḡ_t` at any period.** For any random outcomes `Y` and any random term `b`
common to all units, the difference in means of `Y − b` has the same variance as that of `Y`. -/
theorem var_dim_sub_common (clus : U → C) (DM : FiniteDesign Ξ) (Y : Ξ → U → (U → Bool) → ℝ)
    (b : Ξ → (U → Bool) → ℝ) (z : C → Bool) :
    DM.Var (fun ξ => dim clus (fun i d => Y ξ i d - b ξ d) z)
      = DM.Var (fun ξ => dim clus (Y ξ) z) :=
  DM.Var_congr fun ξ => dim_sub_common clus (Y ξ) (b ξ) z

end SpilloverHeterogeneity
end ExperimentLib
