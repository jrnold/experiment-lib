/-
M34 (continued): asymptotics for the difference in means under random spillover weights.

The source paper (Shirani et al., arXiv:2502.01106, Theorem 3) bounds the Wasserstein distance of
its decomposition by `c√(t log N / N)` through approximate message passing. That machinery is not
used here; the statements below follow from the exact second moments of
`SpilloverHeterogeneity.lean`, Chebyshev, and Causalean's dependency-graph Stein CLT.

* **Order of the inflation term** (finite, two-sided). With `rᵢ = ∑ₖ gₖ² s²ᵢₖ` and both arms of
  size at least `a`, `(∑ᵢ rᵢ)/N² ≤ hetVar ≤ (∑ᵢ rᵢ)/a²` (`hetVar_bounds`), so with arms a fixed
  share of `N` the term is `Θ(mean rᵢ / N)`. Dense: `4σ²‖g‖²/N² ≤ hetVar ≤ 2σ²‖g‖²/(aN)`
  (`hetVar_dense_bounds`); the exact value is `(σ²/N)(‖g‖²/N)(N/n_T + N/n_C)`. Sparse graph:
  `(v/N²) ∑ₖ |N(k)| gₖ² ≤ hetVar ≤ v Δ Ḡ² N / a²` (`hetVar_graph_bounds`) for degree at most
  `Δ` and messages at most `Ḡ`.
* **Consistency** (Chebyshev). `Pr(|DM − E_z[DM under m]| ≥ ε) ≤ (E_z[hetVar] + Var_z(DM under
  m))/ε²` (`pr_dev_dim_spill_le`), so the difference in means converges in probability to its
  mean-weight expectation when both variance parts vanish (`tendsto_pr_dev_dim_spill`). Under the
  balanced design the first part is at most `N r̄ / a²` (`E_hetVar_balanced_le`).
* **Conditional CLT.** Given the assignment, with independent weight entries (`entryDesign`), the
  standardized spillover noise `(DM − E_M DM)/sd_M` is asymptotically standard normal when each
  entry's contribution is at most `Bₙ sd_M` with `Bₙ → 0` and `|supp| Bₙ³ → 0`, `supp` the
  random entries (`clt_dim_spill_cond`). With at most `Δ N` random entries (a graph of bounded
  average degree), bounded weights and messages, both arms at least a fixed share `α` of `N` and
  average spillover noise `(∑ᵢ rᵢ)/N ≥ η > 0`, the conditions hold with `Bₙ ∝ N^{-1/2}`
  (`clt_dim_spill_bounded`). The dependency graph of the entries is the identity (degree 1), so
  Causalean's fixed-degree Stein CLT suffices; the growing-degree version in
  `Deps/GrowingDegreeCLT.lean` is not needed.
* **Joint CLT, conditionally standardized.** If the assignment-dependent hypotheses hold at every
  assignment the design can draw, `(DM − E_M DM)/sd_M` is asymptotically standard normal under
  the joint law of assignment and weights (`clt_dim_spill_mix`; witness in
  `Witness/SpilloverHeterogeneity.lean`). A CLT for `DM` around its overall mean would also need
  a design CLT for `E_M DM` under cluster randomization, which the library does not have for the
  balanced design (not a product design).

See `docs/notes/spillover-heterogeneity-proof-check.md`.
-/
module

public import ExperimentLib.Papers.SpilloverHeterogeneity.SpilloverHeterogeneity
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Stat.FiniteDesign.ProductMeasure
public import Causalean.Mathlib.Probability.SteinMethod.DepGraphCLT
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C κ Ξ : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] [Fintype κ]
  [Fintype Ξ]

/-! ### Order of the inflation term -/

/-- The [total spillover noise](goal) `∑ᵢ rᵢ = ∑ᵢ ∑ₖ gₖ(d)² s²ᵢₖ` for [weight variances](hyp:s2),
[messages](hyp:g) and [a unit-level assignment](hyp:d). -/
noncomputable def totNoise (s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (d : U → Bool) : ℝ :=
  ∑ i, ∑ k, g k d ^ 2 * s2 i k

/-- [Monotonicity of expectation](goal): [`X ≤ Y` pointwise](hyp:h) gives `E X ≤ E Y`. -/
lemma spill_E_mono {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {X Y : Ω → ℝ}
    (h : ∀ ω, X ω ≤ Y ω) : D.E X ≤ D.E Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (D.p_nonneg ω)

section Order

variable (clus : U → C)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma nTreated_le_card (z : C → Bool) : nTreated clus z ≤ Fintype.card U := by
  unfold nTreated
  calc ∑ j, unitTreatInd clus j z ≤ ∑ _j : U, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          rcases unitTreatInd_zero_or_one clus j z with h | h <;> simp [h]
    _ = Fintype.card U := by simp

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma nControl_le_card (z : C → Bool) : nControl clus z ≤ Fintype.card U := by
  unfold nControl
  calc ∑ j, (1 - unitTreatInd clus j z) ≤ ∑ _j : U, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          rcases unitTreatInd_zero_or_one clus j z with h | h <;> simp [h]
    _ = Fintype.card U := by simp

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma nTreated_add_nControl (z : C → Bool) :
    nTreated clus z + nControl clus z = Fintype.card U := by
  unfold nTreated nControl
  rw [← Finset.sum_add_distrib]
  simp

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- With [both arms nonempty](hyp:hz) and [of size at least `a > 0`](hyp:ha,hT,hC), [every
difference-in-means weight satisfies `1/N² ≤ cᵢ² ≤ 1/a²`](goal). -/
lemma dimWeight_sq_bounds (z : C → Bool) (hz : BothArms clus z) (a : ℝ) (ha : 0 < a)
    (hT : a ≤ nTreated clus z) (hC : a ≤ nControl clus z) (i : U) :
    1 / (Fintype.card U : ℝ) ^ 2 ≤ dimWeight clus z i ^ 2 ∧ dimWeight clus z i ^ 2 ≤ 1 / a ^ 2 := by
  have hTN := nTreated_le_card clus z
  have hCN := nControl_le_card clus z
  rw [dimWeight_sq clus z hz]
  rcases unitTreatInd_zero_or_one clus i z with h | h <;> rw [h]
  · simp only [zero_div, sub_zero, zero_add]
    have hCpos : 0 < nControl clus z := lt_of_lt_of_le ha hC
    refine ⟨one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hCpos.le hCN 2),
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hC 2)⟩
  · simp only [sub_self, zero_div, add_zero]
    have hTpos : 0 < nTreated clus z := lt_of_lt_of_le ha hT
    refine ⟨one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hTpos.le hTN 2),
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hT 2)⟩

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **The order of the inflation term.** With [nonnegative weight variances](hyp:hs2) and [both
arms nonempty](hyp:hz) and [of size at least `a > 0`](hyp:ha,hT,hC), [`(∑ᵢ rᵢ)/N² ≤ hetVar ≤
(∑ᵢ rᵢ)/a²`](goal), `rᵢ = ∑ₖ gₖ² s²ᵢₖ`. With both arms a fixed share of `N` the term is of order
`mean rᵢ / N`. -/
theorem hetVar_bounds (s2 : U → κ → ℝ) (hs2 : ∀ i k, 0 ≤ s2 i k) (g : κ → (U → Bool) → ℝ)
    (z : C → Bool) (hz : BothArms clus z) (a : ℝ) (ha : 0 < a) (hT : a ≤ nTreated clus z)
    (hC : a ≤ nControl clus z) :
    totNoise s2 g (lift clus z) / (Fintype.card U : ℝ) ^ 2 ≤ hetVar clus s2 g z ∧
      hetVar clus s2 g z ≤ totNoise s2 g (lift clus z) / a ^ 2 := by
  have hswap : hetVar clus s2 g z
      = ∑ i, dimWeight clus z i ^ 2 * ∑ k, g k (lift clus z) ^ 2 * s2 i k := by
    unfold hetVar
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hr : ∀ i, 0 ≤ ∑ k, g k (lift clus z) ^ 2 * s2 i k := fun i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hs2 i k)
  rw [hswap, totNoise, Finset.sum_div, Finset.sum_div]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (dimWeight_sq_bounds clus z hz a ha hT hC i).1 (hr i)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [div_eq_mul_one_div, mul_comm (∑ k, _)]
    exact mul_le_mul_of_nonneg_right (dimWeight_sq_bounds clus z hz a ha hT hC i).2 (hr i)

lemma one_div_add_one_div_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / x + 1 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x - y)]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Dense order.** With [weight variance `σ² ≥ 0`](hyp:hσ) over `N` for every pair (`κ = U`)
and [both arms nonempty](hyp:hz) and [of size at least `a > 0`](hyp:ha,hT,hC), [`4σ²‖g‖²/N² ≤
hetVar ≤ 2σ²‖g‖²/(aN)`](goal): with `‖g‖² ≍ N` and `a ≍ N`, `hetVar ≍ 1/N`. -/
theorem hetVar_dense_bounds (σ2 : ℝ) (hσ : 0 ≤ σ2) (g : U → (U → Bool) → ℝ) (z : C → Bool)
    (hz : BothArms clus z) (a : ℝ) (ha : 0 < a) (hT : a ≤ nTreated clus z)
    (hC : a ≤ nControl clus z) :
    4 * σ2 * (∑ k, g k (lift clus z) ^ 2) / (Fintype.card U : ℝ) ^ 2
        ≤ hetVar clus (fun _ _ => σ2 / Fintype.card U) g z ∧
      hetVar clus (fun _ _ => σ2 / Fintype.card U) g z
        ≤ 2 * σ2 * (∑ k, g k (lift clus z) ^ 2) / (a * Fintype.card U) := by
  rw [hetVar_dense clus σ2 g z hz]
  have hTpos : 0 < nTreated clus z := lt_of_lt_of_le ha hT
  have hCpos : 0 < nControl clus z := lt_of_lt_of_le ha hC
  have hsum := nTreated_add_nControl clus z
  have hN : (0 : ℝ) < Fintype.card U := by linarith
  have hG : 0 ≤ ∑ k, g k (lift clus z) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hc : 0 ≤ σ2 / Fintype.card U * ∑ k, g k (lift clus z) ^ 2 := by positivity
  have hlo := one_div_add_one_div_ge hTpos hCpos
  rw [hsum] at hlo
  have hhi : 1 / nTreated clus z + 1 / nControl clus z ≤ 2 / a := by
    have h1 : 1 / nTreated clus z ≤ 1 / a := one_div_le_one_div_of_le ha hT
    have h2 : 1 / nControl clus z ≤ 1 / a := one_div_le_one_div_of_le ha hC
    linarith [show 2 / a = 1 / a + 1 / a by ring]
  constructor
  · calc 4 * σ2 * (∑ k, g k (lift clus z) ^ 2) / (Fintype.card U : ℝ) ^ 2
        = σ2 / Fintype.card U * (∑ k, g k (lift clus z) ^ 2) * (4 / Fintype.card U) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hc
  · calc σ2 / Fintype.card U * (∑ k, g k (lift clus z) ^ 2)
          * (1 / nTreated clus z + 1 / nControl clus z)
        ≤ σ2 / Fintype.card U * (∑ k, g k (lift clus z) ^ 2) * (2 / a) :=
          mul_le_mul_of_nonneg_left hhi hc
      _ = _ := by field_simp

omit [Fintype C] [DecidableEq C] in
/-- On [a graph](hyp:G) with [edge weight variance `v`](hyp:v), [the total spillover noise is
`v ∑ₖ |N(k)| gₖ²`](goal). -/
lemma totNoise_graph (G : Graph U) (v : ℝ) (g : U → (U → Bool) → ℝ) (d : U → Bool) :
    totNoise (fun i k => v * adjW G i k) g d = v * ∑ k, ((G.N k).card : ℝ) * g k d ^ 2 := by
  unfold totNoise
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∑ i, g k d ^ 2 * (v * adjW G i k) = g k d ^ 2 * v * ∑ i, adjW G i k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  have hcard : ∑ i, adjW G i k = ((G.N k).card : ℝ) := by
    unfold adjW
    rw [Finset.sum_boole]
    congr 2
    ext i; simp [G.symm i k]
  rw [hcard]
  ring

omit [Fintype C] [DecidableEq C] in
/-- **Sparse order.** On [a graph](hyp:G) with [edge weight variance `v ≥ 0`](hyp:hv), [degrees at
most `Δ`](hyp:hΔ), [messages at most `Ḡ` in absolute value](hyp:hg), and [both arms
nonempty](hyp:hz) and [of size at least `a > 0`](hyp:ha,hT,hC),
[`(v/N²) ∑ₖ |N(k)| gₖ² ≤ hetVar ≤ v Δ Ḡ² N / a²`](goal): with bounded degree and `a ≍ N`,
`hetVar = O(1/N)`, and `Θ(1/N)` when a fixed share of the degree-weighted squared messages stays
positive. -/ theorem hetVar_graph_bounds (G : Graph U) (v : ℝ) (hv : 0 ≤ v) (Δ : ℕ)
    (hΔ : ∀ k, (G.N k).card ≤ Δ) (g : U → (U → Bool) → ℝ) (Gbar : ℝ) (z : C → Bool)
    (hg : ∀ k, |g k (lift clus z)| ≤ Gbar) (hz : BothArms clus z) (a : ℝ) (ha : 0 < a)
    (hT : a ≤ nTreated clus z) (hC : a ≤ nControl clus z) :
    v * (∑ k, ((G.N k).card : ℝ) * g k (lift clus z) ^ 2) / (Fintype.card U : ℝ) ^ 2
        ≤ hetVar clus (fun i k => v * adjW G i k) g z ∧
      hetVar clus (fun i k => v * adjW G i k) g z
        ≤ v * Δ * Gbar ^ 2 * Fintype.card U / a ^ 2 := by
  have hs2 : ∀ i k, 0 ≤ v * adjW G i k := fun i k =>
    mul_nonneg hv (by unfold adjW; split_ifs <;> norm_num)
  obtain ⟨hlo, hhi⟩ := hetVar_bounds clus _ hs2 g z hz a ha hT hC
  rw [totNoise_graph] at hlo hhi
  refine ⟨hlo, hhi.trans ?_⟩
  have htot : v * ∑ k, ((G.N k).card : ℝ) * g k (lift clus z) ^ 2
      ≤ v * Δ * Gbar ^ 2 * Fintype.card U := by
    have : ∑ k, ((G.N k).card : ℝ) * g k (lift clus z) ^ 2 ≤ ∑ _k : U, (Δ : ℝ) * Gbar ^ 2 :=
      Finset.sum_le_sum fun k _ => by
        have h1 : ((G.N k).card : ℝ) ≤ Δ := by exact_mod_cast hΔ k
        have h2 : g k (lift clus z) ^ 2 ≤ Gbar ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg k) 2
        exact mul_le_mul h1 h2 (sq_nonneg _) (Nat.cast_nonneg _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    calc v * ∑ k, ((G.N k).card : ℝ) * g k (lift clus z) ^ 2
        ≤ v * (Fintype.card U * ((Δ : ℝ) * Gbar ^ 2)) := mul_le_mul_of_nonneg_left this hv
      _ = _ := by ring
  exact div_le_div_of_nonneg_right htot (sq_nonneg a)

end Order

/-! ### Consistency -/

section Consistency

variable (clus : U → C)

omit [DecidableEq U] in
/-- Under [any design](hyp:D) and [independent weights of mean `m`](hyp:hmean), [the expected
difference in means is the design expectation of the difference in means under `m`](goal). -/
lemma E_dim_spill (D : FiniteDesign (C → Bool)) (DM : FiniteDesign Ξ) (M : Ξ → U → κ → ℝ)
    (m : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k) :
    (mixDesign D (fun _ => DM)).E (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1)
      = D.E (dim clus (spillOutcome m g a)) := by
  rw [E_mixDesign]
  exact D.E_congr fun z => E_dim_spill_cond clus DM M m g a hmean z

open Classical in
omit [DecidableEq U] in
/-- **Chebyshev for the difference in means.** Under the hypotheses of `var_dim_spill` and for
[`ε > 0`](hyp:hε), [the probability that the difference in means misses its mean-weight
expectation by at least `ε` is at most `(E_z[hetVar] + Var_z(DM under m))/ε²`](goal). -/
theorem pr_dev_dim_spill_le (D : FiniteDesign (C → Bool)) (DM : FiniteDesign Ξ)
    (M : Ξ → U → κ → ℝ) (m s2 : U → κ → ℝ) (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ)
    (hmean : ∀ i k, DM.E (fun ξ => M ξ i k) = m i k)
    (hcov : ∀ i k i' k', (i, k) ≠ (i', k') →
      DM.Cov (fun ξ => M ξ i k) (fun ξ => M ξ i' k') = 0)
    (hvar : ∀ i k, DM.Var (fun ξ => M ξ i k) = s2 i k) {ε : ℝ} (hε : 0 < ε) :
    (mixDesign D (fun _ => DM)).Pr (fun ω => ε ≤ |dim clus (spillOutcome (M ω.2) g a) ω.1
        - D.E (dim clus (spillOutcome m g a))|)
      ≤ (D.E (hetVar clus s2 g) + D.Var (dim clus (spillOutcome m g a))) / ε ^ 2 := by
  have h := (mixDesign D (fun _ => DM)).chebyshev
    (fun ω => dim clus (spillOutcome (M ω.2) g a) ω.1) hε
  rw [E_dim_spill clus D DM M m g a hmean, var_dim_spill clus D DM M m s2 g a hmean hcov hvar]
    at h
  exact h

open Classical Filter Topology in
/-- **Consistency.** For a sequence of experiments satisfying the hypotheses of `var_dim_spill`,
if [the expected inflation term](hyp:hhet) and [the design variance of the difference in means
under the mean weights](hyp:hdes) both tend to zero, then [for every `ε > 0`](hyp:hε) [the
probability that the difference in means misses its mean-weight expectation by at least `ε` tends
to zero](goal). -/
theorem tendsto_pr_dev_dim_spill {U C κ Ξ : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Ξ n)]
    (clus : ∀ n, U n → C n) (D : ∀ n, FiniteDesign (C n → Bool)) (DM : ∀ n, FiniteDesign (Ξ n))
    (M : ∀ n, Ξ n → U n → κ n → ℝ) (m s2 : ∀ n, U n → κ n → ℝ)
    (g : ∀ n, κ n → (U n → Bool) → ℝ) (a : ∀ n, U n → (U n → Bool) → ℝ)
    (hmean : ∀ n i k, (DM n).E (fun ξ => M n ξ i k) = m n i k)
    (hcov : ∀ n i k i' k', (i, k) ≠ (i', k') →
      (DM n).Cov (fun ξ => M n ξ i k) (fun ξ => M n ξ i' k') = 0)
    (hvar : ∀ n i k, (DM n).Var (fun ξ => M n ξ i k) = s2 n i k)
    (hhet : Tendsto (fun n => (D n).E (hetVar (clus n) (s2 n) (g n))) atTop (𝓝 0))
    (hdes : Tendsto (fun n => (D n).Var (dim (clus n) (spillOutcome (m n) (g n) (a n))))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (mixDesign (D n) (fun _ => DM n)).Pr (fun ω =>
        ε ≤ |dim (clus n) (spillOutcome (M n ω.2) (g n) (a n)) ω.1
          - (D n).E (dim (clus n) (spillOutcome (m n) (g n) (a n)))|)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ((D n).E (hetVar (clus n) (s2 n) (g n))
      + (D n).Var (dim (clus n) (spillOutcome (m n) (g n) (a n)))) / ε ^ 2) atTop (𝓝 0) := by
    simpa using (hhet.add hdes).div_const (ε ^ 2)
  refine squeeze_zero (fun n => FiniteDesign.Pr_nonneg _ _) (fun n => ?_) hlim
  classical
  exact pr_dev_dim_spill_le (clus n) (D n) (DM n) (M n) (m n) (s2 n) (g n) (a n) (hmean n)
    (hcov n) (hvar n) hε

omit [DecidableEq U] in
/-- **The inflation term under the balanced design.** Under [the balanced design](hyp:hn)
treating [`n₁` of the `K` clusters](hyp:h0,h1), [all of size `m > 0`](hyp:hsize,hm), with
[nonnegative weight variances](hyp:hs2) and [every unit's `rᵢ` at most `r̄` at every
assignment](hyp:hr), [`E_z[hetVar] ≤ N r̄ / a²`](goal) for any [`0 < a ≤ min(m n₁, m(K −
n₁))`](hyp:ha,haT,haC). With `a ≍ N` this is `O(r̄/N)`. -/
theorem E_hetVar_balanced_le (msz n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = msz) (hm : 0 < msz)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
    (s2 : U → κ → ℝ) (hs2 : ∀ i k, 0 ≤ s2 i k) (g : κ → (U → Bool) → ℝ) (rbar : ℝ)
    (hr : ∀ z i, ∑ k, g k (lift clus z) ^ 2 * s2 i k ≤ rbar) (a : ℝ) (ha : 0 < a)
    (haT : a ≤ (msz : ℝ) * n₁) (haC : a ≤ (msz : ℝ) * (Fintype.card C - n₁)) :
    (balancedDesign (C := C) n₁ hn).E (hetVar clus s2 g)
      ≤ Fintype.card U * rbar / a ^ 2 := by
  rw [balancedDesign, Statistics.DesignBased.E_crdOn]
  refine le_trans (spill_E_mono _ fun S => ?_) (le_of_eq (FiniteDesign.E_const _ _))
  obtain ⟨hT, hC⟩ := arms_balanced clus msz n₁ hsize (S := S)
  have hz := bothArms_of_card clus msz n₁ hsize hm h0 h1 _ (card_filter_decide_mem S)
  refine ((hetVar_bounds clus s2 hs2 g _ hz a ha (hT ▸ haT) (hC ▸ haC)).2).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
  unfold totNoise
  calc ∑ i, ∑ k, g k (lift clus _) ^ 2 * s2 i k ≤ ∑ _i : U, rbar :=
        Finset.sum_le_sum fun i _ => hr _ i
    _ = _ := by simp

end Consistency

/-! ### Conditional CLT, given the assignment -/

section CLT

variable [DecidableEq κ] {E : Type*} [Fintype E]

/-- [Independent weight entries](goal): entry `(i, k)` is drawn from [its own design](hyp:De),
independently of the others. -/
noncomputable abbrev entryDesign (De : U × κ → FiniteDesign E) : FiniteDesign (U × κ → E) :=
  prodDesign De

/-- [The weight matrix](goal) built from [entry values](hyp:w): `Mᵢₖ = w_{(i,k)}(ξ_{(i,k)})`. -/
noncomputable def entryWeights (w : U × κ → E → ℝ) : (U × κ → E) → U → κ → ℝ :=
  fun ξ i k => w (i, k) (ξ (i, k))

omit [Fintype C] [DecidableEq C] in
/-- With independent entries, [the variance of the difference in means over the weights is
`hetVar` with `s²ᵢₖ = Var w_{(i,k)}`](goal) at [any assignment](hyp:z). -/
theorem var_dim_entry (clus : U → C) (De : U × κ → FiniteDesign E) (w : U × κ → E → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ) (z : C → Bool) :
    (entryDesign De).Var (fun ξ => dim clus (spillOutcome (entryWeights w ξ) g a) z)
      = hetVar clus (fun i k => (De (i, k)).Var (w (i, k))) g z :=
  var_dim_spill_cond clus _ _ _ g a
    (fun i k i' k' h => FiniteDesign.Cov_prod_apply_of_ne De h (w (i, k)) (w (i', k')))
    (fun i k => FiniteDesign.Var_prod_apply De (i, k) (w (i, k))) z

omit [Fintype C] [DecidableEq C] in
/-- **The centered difference in means is a sum over the random entries.** If [every entry off
`supp` is constant](hyp:hconst), then at [any assignment](hyp:z) [`DM − E_M DM = ∑_{(i,k) ∈ supp}
cᵢ gₖ (Mᵢₖ − E Mᵢₖ)`](goal). -/
lemma dim_entry_centered (clus : U → C) (De : U × κ → FiniteDesign E) (w : U × κ → E → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ) (z : C → Bool) (supp : Finset (U × κ))
    (hconst : ∀ p, p ∉ supp → ∀ e e', w p e = w p e') (ξ : U × κ → E) :
    dim clus (spillOutcome (entryWeights w ξ) g a) z
        - (entryDesign De).E (fun ξ => dim clus (spillOutcome (entryWeights w ξ) g a) z)
      = ∑ p ∈ supp, dimWeight clus z p.1 * g p.2 (lift clus z) * (w p (ξ p) - (De p).E (w p)) := by
  rw [E_dim_spill_cond clus (entryDesign De) (entryWeights w) (fun i k => (De (i, k)).E (w (i, k)))
    g a (fun i k => FiniteDesign.E_prod_apply De (i, k) (w (i, k))) z,
    dim_eq_sum_dimWeight, dim_eq_sum_dimWeight, ← Finset.sum_sub_distrib]
  rw [Finset.sum_subset (Finset.subset_univ supp) fun p _ hp => by
    have : (De p).E (w p) = w p (ξ p) := by
      rw [(De p).E_congr fun e => hconst p hp e (ξ p), FiniteDesign.E_const]
    rw [this, sub_self, mul_zero], Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [spillOutcome, entryWeights]
  rw [show ∑ k, dimWeight clus z i * g k (lift clus z)
        * (w (i, k) (ξ (i, k)) - (De (i, k)).E (w (i, k)))
      = dimWeight clus z i * ∑ k, w (i, k) (ξ (i, k)) * g k (lift clus z)
        - dimWeight clus z i * ∑ k, (De (i, k)).E (w (i, k)) * g k (lift clus z) by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring]
  ring

open MeasureTheory ProbabilityTheory in
/-- The [dependency graph of variables that each read one coordinate](goal) of [a product
design](hyp:D), through [an injective coordinate map](hyp:π,hπ), when [each variable depends only
on its coordinate](hyp:hX): distinct variables are independent, so each neighborhood is the
variable itself. -/
noncomputable def coordDepGraph {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (D : ι → FiniteDesign α)
    {P : Type*} [DecidableEq P] (π : P → ι) (hπ : Function.Injective π)
    (X : P → (ι → α) → ℝ) (hX : ∀ p (ω ω' : ι → α), ω (π p) = ω' (π p) → X p ω = X p ω') :
    Causalean.Mathlib.Probability.SteinMethod.DepGraph X (prodDesign D).toMeasure where
  G p q := p = q
  decG := inferInstance
  refl _ := rfl
  symm _ _ h := h.symm
  meas _ := measurable_of_countable _
  indep A B hAB := by
    classical
    refine indepFun_prodDesign_of_depends_on_disjoint_blocks D (S := A.image π)
      (T := B.image π) ?_ _ _ ?_ ?_
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hxB
      exact hAB p hp q hq (hπ hqp).symm
    · intro ω ω' h
      funext k
      exact hX k ω ω' (h _ (Finset.mem_image_of_mem π k.2))
    · intro ω ω' h
      funext k
      exact hX k ω ω' (h _ (Finset.mem_image_of_mem π k.2))

open MeasureTheory ProbabilityTheory Filter Topology in
/-- **Conditional CLT for the difference in means under random weights.** Fix, for each `n`,
[a clustering and an assignment](hyp:clus,z), [independent weight entries](hyp:De,w) that are
[constant off a set `supp` of random entries](hyp:hconst), messages and fixed parts, with
[positive inflation `hetVar`](hyp:hpos). If [every random entry's contribution
`|cᵢ gₖ (Mᵢₖ − E Mᵢₖ)|` is at most `Bₙ · sd_M`](hyp:hB,hbound), `sd_M = √hetVar`, with [`Bₙ →
0`](hyp:hB0) and [`|supp| Bₙ³ → 0`](hyp:hNB3), then [the CDF of `(DM − E_M DM)/sd_M` under the
weights converges to the standard normal CDF](goal) at every [`x`](hyp:x). -/
theorem clt_dim_spill_cond {U κ C E : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    [∀ n, Fintype (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, MeasurableSingletonClass (E n)]
    (clus : ∀ n, U n → C n) (z : ∀ n, C n → Bool)
    (De : ∀ n, U n × κ n → FiniteDesign (E n)) (w : ∀ n, U n × κ n → E n → ℝ)
    (g : ∀ n, κ n → (U n → Bool) → ℝ) (a : ∀ n, U n → (U n → Bool) → ℝ)
    (supp : ∀ n, Finset (U n × κ n))
    (hconst : ∀ n p, p ∉ supp n → ∀ e e', w n p e = w n p e')
    (hpos : ∀ n, 0 < hetVar (clus n) (fun i k => (De n (i, k)).Var (w n (i, k))) (g n) (z n))
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n, ∀ p ∈ supp n, ∀ e, |dimWeight (clus n) (z n) p.1
        * g n p.2 (lift (clus n) (z n)) * (w n p e - (De n p).E (w n p))|
      ≤ B n * Real.sqrt (hetVar (clus n) (fun i k => (De n (i, k)).Var (w n (i, k))) (g n) (z n)))
    (hB0 : Tendsto B atTop (𝓝 0))
    (hNB3 : Tendsto (fun n => ((supp n).card : ℝ) * B n ^ 3) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => (entryDesign (De n)).Pr (fun ξ =>
        (dim (clus n) (spillOutcome (entryWeights (w n) ξ) (g n) (a n)) (z n)
          - (entryDesign (De n)).E
            (fun ξ => dim (clus n) (spillOutcome (entryWeights (w n) ξ) (g n) (a n)) (z n)))
        / Real.sqrt ((entryDesign (De n)).Var
            (fun ξ => dim (clus n) (spillOutcome (entryWeights (w n) ξ) (g n) (a n)) (z n)))
          ≤ x)) atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  classical
  set T : ∀ n, (U n × κ n → E n) → ℝ :=
    fun n ξ => dim (clus n) (spillOutcome (entryWeights (w n) ξ) (g n) (a n)) (z n)
  set H : ℕ → ℝ := fun n => hetVar (clus n) (fun i k => (De n (i, k)).Var (w n (i, k))) (g n) (z n)
  have hVar : ∀ n, (entryDesign (De n)).Var (T n) = H n := fun n =>
    var_dim_entry (clus n) (De n) (w n) (g n) (a n) (z n)
  set sd : ℕ → ℝ := fun n => Real.sqrt (H n)
  have hsd : ∀ n, 0 < sd n := fun n => Real.sqrt_pos.mpr (hpos n)
  set X : ∀ n, ↥(supp n) → (U n × κ n → E n) → ℝ := fun n p ξ =>
    dimWeight (clus n) (z n) p.1.1 * g n p.1.2 (lift (clus n) (z n))
      * (w n p.1 (ξ p.1) - (De n p.1).E (w n p.1)) / sd n
  have hXdep : ∀ n (p : ↥(supp n)) (ω ω' : U n × κ n → E n), ω p.1 = ω' p.1 →
      X n p ω = X n p ω' := fun n p ω ω' h => by simp only [X, h]
  set DG := fun n => coordDepGraph (De n) (fun p : ↥(supp n) => p.1) Subtype.val_injective (X n)
    (hXdep n)
  have hdeg : ∀ n p, ((DG n).nbhd p).card ≤ 1 := fun n p => by
    refine Finset.card_le_one.mpr fun q hq r hr => ?_
    rw [Causalean.Mathlib.Probability.SteinMethod.DepGraph.mem_nbhd_iff] at hq hr
    exact hq.symm.trans hr
  have hbound' : ∀ n p ω, |X n p ω| ≤ B n := fun n p ω => by
    simp only [X]
    rw [abs_div, abs_of_pos (hsd n), div_le_iff₀ (hsd n)]
    exact hbound n p.1 p.2 (ω p.1)
  have hsum : ∀ n ξ, Causalean.Mathlib.Probability.SteinMethod.depSum (X n) ξ
      = (T n ξ - (entryDesign (De n)).E (T n)) / sd n := fun n ξ => by
    have hc := dim_entry_centered (clus n) (De n) (w n) (g n) (a n) (z n) (supp n) (hconst n) ξ
    have hs : Causalean.Mathlib.Probability.SteinMethod.depSum (X n) ξ
        = (∑ p ∈ supp n, dimWeight (clus n) (z n) p.1 * g n p.2 (lift (clus n) (z n))
            * (w n p (ξ p) - (De n p).E (w n p))) / sd n := by
      simp only [Causalean.Mathlib.Probability.SteinMethod.depSum, X]
      rw [← Finset.sum_div]
      congr 1
      exact Finset.sum_coe_sort (supp n)
        (fun p => dimWeight (clus n) (z n) p.1 * g n p.2 (lift (clus n) (z n))
          * (w n p (ξ p) - (De n p).E (w n p)))
    rw [hs, ← hc]
  have hmean : ∀ n p, ∫ ω, X n p ω ∂(entryDesign (De n)).toMeasure = 0 := fun n p => by
    rw [← FiniteDesign.E_eq_integral]
    have hE : (entryDesign (De n)).E (fun ξ => w n p.1 (ξ p.1)) = (De n p.1).E (w n p.1) :=
      FiniteDesign.E_prod_apply (De n) p.1 (w n p.1)
    simp only [X, div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_const_mul, FiniteDesign.E_sub, hE,
      FiniteDesign.E_const, sub_self, mul_zero, zero_mul]
  have hvar : ∀ n, ∫ ω, (Causalean.Mathlib.Probability.SteinMethod.depSum (X n) ω) ^ 2
      ∂(entryDesign (De n)).toMeasure = 1 := fun n => by
    rw [← FiniteDesign.E_eq_integral]
    simp only [hsum]
    rw [show (fun ω => ((T n ω - (entryDesign (De n)).E (T n)) / sd n) ^ 2)
        = fun ω => (T n ω - (entryDesign (De n)).E (T n)) ^ 2 * (1 / sd n ^ 2) by
          funext ω; field_simp,
      FiniteDesign.E_mul_const]
    change (entryDesign (De n)).Var (T n) * (1 / sd n ^ 2) = 1
    have h2 : sd n ^ 2 = H n := Real.sq_sqrt (hpos n).le
    have hH : H n ≠ 0 := (hpos n).ne'
    rw [hVar, h2, mul_one_div, div_self hH]
  have hNB3' : Tendsto (fun n => (Fintype.card ↥(supp n) : ℝ) * B n ^ 3) atTop (𝓝 0) := by
    simpa only [Fintype.card_coe] using hNB3
  have hclt := Causalean.Mathlib.Probability.SteinMethod.stein_cdf_clt_of_depGraph
    (fun n => (entryDesign (De n)).toMeasure) X DG 1 hdeg B hB hbound' hB0 hNB3' hmean hvar x
  rw [ProbabilityTheory.stdNormalCDF_eq_measureReal_Iic]
  refine hclt.congr fun n => ?_
  rw [Measure.real, Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
    FiniteDesign.Pr_eq_measureReal, Measure.real]
  have hset : Causalean.Mathlib.Probability.SteinMethod.depSum (X n) ⁻¹' Set.Iic x
      = {ω | (T n ω - (entryDesign (De n)).E (T n))
          / Real.sqrt ((entryDesign (De n)).Var (T n)) ≤ x} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hsum, hVar, sd]
  rw [hset]

open MeasureTheory ProbabilityTheory Filter Topology in
/-- **Conditional CLT in the bounded regime.** In the setting of `clt_dim_spill_cond`, suppose
[both arms are nonempty](hyp:hz) and [at least a share `α > 0` of the `N` units](hyp:hα,hT,hC),
[weights are bounded by `W`](hyp:hW,hw), [messages by `Ḡ`](hyp:hG,hg), [there are at most `Δ N`
random entries](hyp:hsupp) (a graph of bounded average degree), [the average spillover noise
`(∑ᵢ rᵢ)/N` is at least `η > 0`](hyp:hη,hnoise), and [`N → ∞`](hyp:hN). Then [the CDF of `(DM −
E_M DM)/sd_M` under the weights converges to the standard normal CDF](goal) at every
[`x`](hyp:x). The bound is `Bₙ = 2WḠ/(α√η) · N^{-1/2}`, so `|supp| Bₙ³ = O(N^{-1/2})`. -/
theorem clt_dim_spill_bounded {U κ C E : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, DecidableEq (U n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    [∀ n, Fintype (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, MeasurableSingletonClass (E n)]
    (clus : ∀ n, U n → C n) (z : ∀ n, C n → Bool)
    (De : ∀ n, U n × κ n → FiniteDesign (E n)) (w : ∀ n, U n × κ n → E n → ℝ)
    (g : ∀ n, κ n → (U n → Bool) → ℝ) (a : ∀ n, U n → (U n → Bool) → ℝ)
    (supp : ∀ n, Finset (U n × κ n))
    (hconst : ∀ n p, p ∉ supp n → ∀ e e', w n p e = w n p e')
    (hz : ∀ n, BothArms (clus n) (z n)) (α : ℝ) (hα : 0 < α)
    (hT : ∀ n, α * Fintype.card (U n) ≤ nTreated (clus n) (z n))
    (hC : ∀ n, α * Fintype.card (U n) ≤ nControl (clus n) (z n))
    (W Gbar : ℝ) (hW : 0 ≤ W) (hG : 0 ≤ Gbar) (hw : ∀ n p e, |w n p e| ≤ W)
    (hg : ∀ n k, |g n k (lift (clus n) (z n))| ≤ Gbar)
    (Δ : ℝ) (hsupp : ∀ n, ((supp n).card : ℝ) ≤ Δ * Fintype.card (U n))
    (η : ℝ) (hη : 0 < η)
    (hnoise : ∀ n, η * Fintype.card (U n)
      ≤ totNoise (fun i k => (De n (i, k)).Var (w n (i, k))) (g n) (lift (clus n) (z n)))
    (hN : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun n => (entryDesign (De n)).Pr (fun ξ =>
        (dim (clus n) (spillOutcome (entryWeights (w n) ξ) (g n) (a n)) (z n)
          - (entryDesign (De n)).E
            (fun ξ => dim (clus n) (spillOutcome (entryWeights (w n) ξ) (g n) (a n)) (z n)))
        / Real.sqrt ((entryDesign (De n)).Var
            (fun ξ => dim (clus n) (spillOutcome (entryWeights (w n) ξ) (g n) (a n)) (z n)))
          ≤ x)) atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  classical
  have hNpos : ∀ n, (0 : ℝ) < Fintype.card (U n) := fun n =>
    lt_of_lt_of_le (nTreated_pos (clus n) (z n) (hz n)) (nTreated_le_card (clus n) (z n))
  have hs2 : ∀ n (i : U n) (k : κ n), 0 ≤ (De n (i, k)).Var (w n (i, k)) := fun n i k =>
    (De n (i, k)).E_nonneg fun _ => sq_nonneg _
  have hlow : ∀ n, η / Fintype.card (U n)
      ≤ hetVar (clus n) (fun i k => (De n (i, k)).Var (w n (i, k))) (g n) (z n) := fun n => by
    have hNp := hNpos n
    refine le_trans ?_ (hetVar_bounds (clus n) _ (hs2 n) (g n) (z n) (hz n) _
      (mul_pos hα hNp) (hT n) (hC n)).1
    rw [div_le_div_iff₀ hNp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hnoise n) hNp.le]
  have hpos : ∀ n, 0 < hetVar (clus n) (fun i k => (De n (i, k)).Var (w n (i, k))) (g n) (z n) :=
    fun n => lt_of_lt_of_le (div_pos hη (hNpos n)) (hlow n)
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  set K : ℝ := 2 * W * Gbar / (α * Real.sqrt η) with hK
  have hK0 : 0 ≤ K := by positivity
  have hB : ∀ n, 0 ≤ K / Real.sqrt (Fintype.card (U n)) := fun n =>
    div_nonneg hK0 (Real.sqrt_nonneg _)
  have hsN : ∀ n, Real.sqrt (Fintype.card (U n)) * Real.sqrt (Fintype.card (U n))
      = (Fintype.card (U n) : ℝ) := fun n => Real.mul_self_sqrt (hNpos n).le
  have hbound : ∀ n, ∀ p ∈ supp n, ∀ e, |dimWeight (clus n) (z n) p.1
        * g n p.2 (lift (clus n) (z n)) * (w n p e - (De n p).E (w n p))|
      ≤ K / Real.sqrt (Fintype.card (U n)) * Real.sqrt
          (hetVar (clus n) (fun i k => (De n (i, k)).Var (w n (i, k))) (g n) (z n)) := by
    intro n p _ e
    have hNp := hNpos n
    have hsNp : 0 < Real.sqrt (Fintype.card (U n)) := Real.sqrt_pos.mpr hNp
    have hc : |dimWeight (clus n) (z n) p.1| ≤ 1 / (α * Fintype.card (U n)) := by
      have h := (dimWeight_sq_bounds (clus n) (z n) (hz n) _ (mul_pos hα hNp) (hT n) (hC n)
        p.1).2
      rw [← one_div_pow] at h
      have h' := sq_le_sq.mp h
      rwa [abs_of_pos (by positivity : (0 : ℝ) < 1 / (α * Fintype.card (U n)))] at h'
    have hEw : |(De n p).E (w n p)| ≤ W := by
      have h1 := spill_E_mono (De n p) (X := fun _ => -W) (Y := w n p)
        fun e => (abs_le.mp (hw n p e)).1
      have h2 := spill_E_mono (De n p) (X := w n p) (Y := fun _ => W)
        fun e => (abs_le.mp (hw n p e)).2
      rw [FiniteDesign.E_const] at h1 h2
      exact abs_le.mpr ⟨h1, h2⟩
    have hdiff : |w n p e - (De n p).E (w n p)| ≤ 2 * W := by
      linarith [abs_sub (w n p e) ((De n p).E (w n p)), hw n p e]
    calc |dimWeight (clus n) (z n) p.1 * g n p.2 (lift (clus n) (z n))
          * (w n p e - (De n p).E (w n p))|
        = |dimWeight (clus n) (z n) p.1| * |g n p.2 (lift (clus n) (z n))|
          * |w n p e - (De n p).E (w n p)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 / (α * Fintype.card (U n)) * Gbar * (2 * W) :=
          mul_le_mul (mul_le_mul hc (hg n p.2) (abs_nonneg _) (by positivity)) hdiff
            (abs_nonneg _) (by positivity)
      _ = K / Real.sqrt (Fintype.card (U n)) * Real.sqrt (η / Fintype.card (U n)) := by
          rw [Real.sqrt_div hη.le, hK, div_mul_div_comm, hsN n]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlow n)) (hB n)
  have hsqrt : Tendsto (fun n => Real.sqrt (Fintype.card (U n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN
  have hB0 : Tendsto (fun n => K / Real.sqrt (Fintype.card (U n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hNB3 : Tendsto (fun n => ((supp n).card : ℝ) * (K / Real.sqrt (Fintype.card (U n))) ^ 3)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hB n) 3))
      (fun n => ?_) ((tendsto_const_nhds (x := Δ * K ^ 3)).div_atTop hsqrt)
    have hsNp : 0 < Real.sqrt (Fintype.card (U n)) := Real.sqrt_pos.mpr (hNpos n)
    calc ((supp n).card : ℝ) * (K / Real.sqrt (Fintype.card (U n))) ^ 3
        ≤ Δ * Fintype.card (U n) * (K / Real.sqrt (Fintype.card (U n))) ^ 3 :=
          mul_le_mul_of_nonneg_right (hsupp n) (pow_nonneg (hB n) 3)
      _ = Δ * K ^ 3 / Real.sqrt (Fintype.card (U n)) := by
          have hss := hsN n
          set r := Real.sqrt (Fintype.card (U n)) with hr
          rw [← hss]
          field_simp
  exact clt_dim_spill_cond clus z De w g a supp hconst hpos
    (fun n => K / Real.sqrt (Fintype.card (U n))) hB hbound hB0 hNB3 x

/-- [The difference in means standardized by its mean and standard deviation over the weights,
given the assignment](goal): `(DM − E_M DM)/sd_M`, for [a clustering](hyp:clus), [independent
weight entries](hyp:De,w), [messages](hyp:g), [a fixed part](hyp:a), [an assignment](hyp:z) and
[a weight draw](hyp:ξ). -/
noncomputable def studDim (clus : U → C) (De : U × κ → FiniteDesign E) (w : U × κ → E → ℝ)
    (g : κ → (U → Bool) → ℝ) (a : U → (U → Bool) → ℝ) (z : C → Bool) (ξ : U × κ → E) : ℝ :=
  (dim clus (spillOutcome (entryWeights w ξ) g a) z
      - (entryDesign De).E (fun ξ => dim clus (spillOutcome (entryWeights w ξ) g a) z))
    / Real.sqrt ((entryDesign De).Var (fun ξ => dim clus (spillOutcome (entryWeights w ξ) g a) z))

omit [DecidableEq κ] in
/-- If [`f` is within `M` of `c` on the support of a design](hyp:h), [so is its
expectation](goal). -/
lemma spill_abs_E_sub_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (f : Ω → ℝ) (c M : ℝ)
    (h : ∀ ω, D.p ω ≠ 0 → |f ω - c| ≤ M) : |D.E f - c| ≤ M := by
  have h1 : D.E f - c = ∑ ω, D.p ω * (f ω - c) := by
    simp only [FiniteDesign.E, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, D.p_sum,
      one_mul]
  rw [h1]
  calc |∑ ω, D.p ω * (f ω - c)| ≤ ∑ ω, |D.p ω * (f ω - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, D.p ω * M := Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (D.p_nonneg ω)]
        by_cases hω : D.p ω = 0
        · simp [hω]
        · exact mul_le_mul_of_nonneg_left (h ω hω) (D.p_nonneg ω)
    _ = M := by rw [← Finset.sum_mul, D.p_sum, one_mul]

open MeasureTheory ProbabilityTheory Filter Topology in
/-- **CLT over the design and the weights.** Draw [the assignment from any design `Dₙ`](hyp:D)
and, independently, [the weight entries](hyp:De,w). Suppose the hypotheses of
`clt_dim_spill_bounded` that involve the assignment hold [at every assignment `Dₙ` can
draw](hyp:hgood): both arms nonempty and at least `α N` units, messages at most `Ḡ`, and average
spillover noise at least `η`. The others are as there: [entries constant off
`supp`](hyp:hconst), [bounded by `W`](hyp:hw), [at most `Δ N` random entries](hyp:hsupp), [`N →
∞`](hyp:hN). Then [the CDF of the conditionally standardized difference in means `(DM − E_M
DM)/sd_M` under the joint law converges to the standard normal CDF](goal) at every [`x`](hyp:x).
The proof applies the conditional CLT along a worst-case sequence of assignments, so the
convergence is uniform over the support. This is not a CLT for `DM` around its overall mean: that
would also need a design CLT for `E_M DM` (see the module docstring). -/
theorem clt_dim_spill_mix {U κ C E : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, DecidableEq (U n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, Fintype (C n)]
    [∀ n, DecidableEq (C n)]
    [∀ n, Fintype (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, MeasurableSingletonClass (E n)]
    (clus : ∀ n, U n → C n) (D : ∀ n, FiniteDesign (C n → Bool))
    (De : ∀ n, U n × κ n → FiniteDesign (E n)) (w : ∀ n, U n × κ n → E n → ℝ)
    (g : ∀ n, κ n → (U n → Bool) → ℝ) (a : ∀ n, U n → (U n → Bool) → ℝ)
    (supp : ∀ n, Finset (U n × κ n))
    (hconst : ∀ n p, p ∉ supp n → ∀ e e', w n p e = w n p e')
    (α : ℝ) (hα : 0 < α) (W Gbar : ℝ) (hW : 0 ≤ W) (hG : 0 ≤ Gbar) (hw : ∀ n p e, |w n p e| ≤ W)
    (Δ : ℝ) (hsupp : ∀ n, ((supp n).card : ℝ) ≤ Δ * Fintype.card (U n))
    (η : ℝ) (hη : 0 < η)
    (hgood : ∀ n z, (D n).p z ≠ 0 →
      BothArms (clus n) z ∧ α * Fintype.card (U n) ≤ nTreated (clus n) z ∧
        α * Fintype.card (U n) ≤ nControl (clus n) z ∧
        (∀ k, |g n k (lift (clus n) z)| ≤ Gbar) ∧
        η * Fintype.card (U n)
          ≤ totNoise (fun i k => (De n (i, k)).Var (w n (i, k))) (g n) (lift (clus n) z))
    (hN : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun n => (mixDesign (D n) (fun _ => entryDesign (De n))).Pr (fun ω =>
        studDim (clus n) (De n) (w n) (g n) (a n) ω.1 ω.2 ≤ x)) atTop
      (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  classical
  set Φ := ProbabilityTheory.stdNormalCDF x
  set f : ∀ n, (C n → Bool) → ℝ := fun n z =>
    (entryDesign (De n)).Pr (fun ξ => studDim (clus n) (De n) (w n) (g n) (a n) z ξ ≤ x)
  have hmix : ∀ n, (mixDesign (D n) (fun _ => entryDesign (De n))).Pr (fun ω =>
      studDim (clus n) (De n) (w n) (g n) (a n) ω.1 ω.2 ≤ x) = (D n).E (f n) := fun n =>
    Pr_mixDesign _ _ _
  have hex : ∀ n, ∃ z, (D n).p z ≠ 0 ∧ ∀ z', (D n).p z' ≠ 0 → |f n z' - Φ| ≤ |f n z - Φ| := by
    intro n
    have hne : (univ.filter fun z => (D n).p z ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have h0 : ∑ z, (D n).p z = 0 := Finset.sum_eq_zero fun z hz => not_not.mp (h hz)
      rw [(D n).p_sum] at h0
      exact one_ne_zero h0
    obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image _ (fun z => |f n z - Φ|) hne
    exact ⟨z, (Finset.mem_filter.mp hz).2, fun z' hz' =>
      hmax z' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩)⟩
  choose zs hzs using hex
  have hc : Tendsto (fun n => f n (zs n)) atTop (𝓝 Φ) :=
    clt_dim_spill_bounded clus zs De w g a supp hconst
      (fun n => (hgood n _ (hzs n).1).1) α hα (fun n => (hgood n _ (hzs n).1).2.1)
      (fun n => (hgood n _ (hzs n).1).2.2.1) W Gbar hW hG hw
      (fun n => (hgood n _ (hzs n).1).2.2.2.1) Δ hsupp η hη
      (fun n => (hgood n _ (hzs n).1).2.2.2.2) hN x
  rw [tendsto_iff_norm_sub_tendsto_zero] at hc ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hc
  simp only [Real.norm_eq_abs]
  rw [hmix]
  exact spill_abs_E_sub_le (D n) (f n) Φ _ fun z hz => (hzs n).2 z hz

end CLT

end ExperimentLib
