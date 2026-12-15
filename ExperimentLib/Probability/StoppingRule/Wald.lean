module

public import ExperimentLib.Probability.StoppingRule.Bridge
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Wald's identity and optional stopping for product martingales

For i.i.d. observations `X 0, X 1, …` and a stopping rule with stopping time `N`:

* **Wald's identity** [wald1945]: if `z(X 0)` is integrable and `E N < ∞`, then
  `E[∑_{k<N} z(X k)] = E N · E z(X 0)`.
* **Optional stopping for products of mean-one factors**: if `E g(X n) = 1` for a nonnegative
  `g`, then `M n = ∏_{k<n} g(X k)` has `E M_{min(N,K)} = 1` for every `K`, and
  `E[M_N; N < ∞] = 1` as soon as `E[M_K; N > K] → 0`. With `g = e^{t z}/φ(t)` this is Wald's
  fundamental identity; with `g = f₁/f₀` it is the change of measure behind the SPRT.

## Main results

* `StoppingRule.integral_stoppedSum`: Wald's identity, from PaperLib's
  `integral_stoppedValue_partialSumProcess_of_indep` through the bridge of `StoppingRule.Bridge`.
* `StoppingRule.lintegral_prod_stopMin`: `E ∏_{k < min(N,K)} g(X k) = 1`.
* `StoppingRule.lintegral_prod_stopped`: `E[∏_{k<N} g(X k); N < ∞] = 1` under the vanishing
  condition.

## Implementation notes

Wald's identity is PaperLib's (optional stopping of `S_n - n E z` with a uniform conditional
`L¹` bound on the increments), applied with the prefix filtration of the observations `X`, so
`z(X k)` may be any measurable function of observations in any space. It holds under
`E N < ∞`; Wald's own truncation argument fails, since its bound on the remainder does not hold
for unbounded increments (see `docs/notes/wald-1945-proof-check.md`). The optional stopping
theorem for products uses only the independence of `X n` from the first `n` observations
(`lintegral_mul_comp_eq`), not Mathlib's martingale API: the stopped product satisfies a
one-step recursion.

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ExperimentLib
namespace Probability
namespace StoppingRule

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
variable {X : ℕ → Ω → α} (τ : StoppingRule X) {P : Measure Ω}

/-- PaperLib's Wald identities apply to `z(X k)` with the prefix filtration of `X`: the
increments are adapted, independent of the past, and identically distributed. -/
theorem wald_hyps (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {z : α → ℝ} (hz : Measurable z) :
    (∀ k, StronglyMeasurable[prefixFiltration X hX (k + 1)] (fun ω => z (X k ω))) ∧
      (∀ k, Indep (prefixFiltration X hX k)
        (MeasurableSpace.comap (fun ω => z (X k ω)) inferInstance) P) ∧
      ∀ k, IdentDistrib (fun ω => z (X k ω)) (fun ω => z (X 0 ω)) P P :=
  ⟨stronglyMeasurable_prefixFiltration_comp hX hz, indep_prefixFiltration_comp hX hind hz,
    fun k => (hid k).comp hz⟩

/-- The stopped sum `∑_{k<N} z(X k)` is integrable when `E N < ∞` and `z(X 0)` is
integrable. From PaperLib's `integrable_stoppedValue_partialSumProcess_of_indep`. -/
theorem integrable_stoppedSum [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    {z : α → ℝ} (hz : Measurable z) (hzi : Integrable (fun ω => z (X 0 ω)) P)
    (hN : ∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P ≠ ⊤) :
    Integrable (fun ω => ∑ k ∈ range (τ.stopIndex ω), z (X k ω)) P := by
  obtain ⟨hm, hi, hd⟩ := wald_hyps hX hind hid hz
  have h := integrable_stoppedValue_partialSumProcess_of_indep hm hi hd hzi
    (τ.isStoppingTime_stopTime hX) hN
  exact h.congr (τ.stoppedValue_stopTime_ae _
    (τ.measure_stopTime_eq_top_of_lintegral_ne_top hX P hN))

/-- **Wald's identity**: for i.i.d. observations, an integrable `z(X 0)` and a stopping rule with
`E N < ∞`, `E[∑_{k<N} z(X k)] = E N · E z(X 0)`. From PaperLib's
`integral_stoppedValue_partialSumProcess_of_indep`. -/
theorem integral_stoppedSum [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    {z : α → ℝ} (hz : Measurable z) (hzi : Integrable (fun ω => z (X 0 ω)) P)
    (hN : ∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P ≠ ⊤) :
    ∫ ω, ∑ k ∈ range (τ.stopIndex ω), z (X k ω) ∂P =
      (∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P).toReal * ∫ ω, z (X 0 ω) ∂P := by
  obtain ⟨hm, hi, hd⟩ := wald_hyps hX hind hid hz
  have h := integral_stoppedValue_partialSumProcess_of_indep hm hi hd hzi
    (τ.isStoppingTime_stopTime hX) hN
  rw [integral_congr_ae (τ.stoppedValue_stopTime_ae _
    (τ.measure_stopTime_eq_top_of_lintegral_ne_top hX P hN))] at h
  exact h.trans (mul_comm _ _)

/-- The stopped product `∏_{k < min(N,K)} g(X k)`. -/
noncomputable def stoppedProd (X : ℕ → Ω → α) (g : α → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∏ k ∈ range n, g (X k ω)

theorem measurable_pastSigma_stoppedProd {g : α → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable[pastSigma X n] (stoppedProd X g n) :=
  Finset.measurable_prod _ fun _ hk => hg.comp (measurable_pastSigma X (mem_range.1 hk))

/-- Optional stopping for a product of independent mean-one factors, at the bounded time
`min(N, K)`: `E ∏_{k < min(N,K)} g(X k) = 1`. -/
theorem lintegral_prod_stopMin [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) {g : α → ℝ≥0∞} (hg : Measurable g)
    (hg1 : ∀ n, ∫⁻ ω, g (X n ω) ∂P = 1) (K : ℕ) :
    ∫⁻ ω, stoppedProd X g (τ.stopMin K ω) ω ∂P = 1 := by
  induction K with
  | zero => simp [stopMin_zero, stoppedProd]
  | succ K ih =>
    have hF : Measurable[pastSigma X K]
        ((τ.cont K).indicator (stoppedProd X g K)) :=
      (measurable_pastSigma_stoppedProd hg K).indicator (τ.measurableSet_cont K)
    have hsplit_succ : (fun ω => stoppedProd X g (τ.stopMin (K + 1) ω) ω) = fun ω =>
        (τ.cont K)ᶜ.indicator (fun ω => stoppedProd X g (τ.stopMin K ω) ω) ω +
          (τ.cont K).indicator (stoppedProd X g K) ω * g (X K ω) := by
      funext ω
      rw [τ.stopMin_succ]
      by_cases hω : ω ∈ τ.cont K
      · simp [hω, stoppedProd, prod_range_succ]
      · simp [hω]
    have hsplit : (fun ω => stoppedProd X g (τ.stopMin K ω) ω) = fun ω =>
        (τ.cont K)ᶜ.indicator (fun ω => stoppedProd X g (τ.stopMin K ω) ω) ω +
          (τ.cont K).indicator (stoppedProd X g K) ω := by
      funext ω
      by_cases hω : ω ∈ τ.cont K
      · simp [hω, τ.stopMin_of_mem K hω]
      · simp [hω]
    have hFm : Measurable ((τ.cont K).indicator (stoppedProd X g K)) :=
      hF.mono (pastSigma_le hX K) le_rfl
    have hm2 : Measurable fun ω => (τ.cont K).indicator (stoppedProd X g K) ω * g (X K ω) :=
      hFm.mul (hg.comp (hX K))
    rw [hsplit_succ, lintegral_add_right _ hm2,
      lintegral_mul_comp_eq hX hind K hF hg, hg1, mul_one, ← lintegral_add_right _ hFm,
      ← hsplit, ih]

/-- `E[M_{min(N,K)}]` splits into the stopped part on `{N ≤ K}` and `E[M_K; N > K]`. -/
theorem lintegral_prod_stopMin_split (hX : ∀ n, Measurable (X n)) (g : α → ℝ≥0∞) (K : ℕ) :
    ∫⁻ ω, stoppedProd X g (τ.stopMin K ω) ω ∂P =
      ∫⁻ ω in (τ.cont K)ᶜ, stoppedProd X g (τ.stopIndex ω) ω ∂P +
        ∫⁻ ω in τ.cont K, stoppedProd X g K ω ∂P := by
  have hc := τ.measurableSet_cont' hX K
  rw [← lintegral_add_compl _ hc, add_comm]
  congr 1
  · exact setLIntegral_congr_fun hc.compl fun ω hω => by rw [τ.stopMin_of_not_mem K hω]
  · exact setLIntegral_congr_fun hc fun ω hω => by rw [τ.stopMin_of_mem K hω]

/-- **Optional stopping at the stopping time** for a product of independent mean-one factors:
if `E[M_K; N > K] → 0` then `E[M_N; N < ∞] = 1`. -/
theorem lintegral_prod_stopped [IsProbabilityMeasure P] (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) {g : α → ℝ≥0∞} (hg : Measurable g)
    (hg1 : ∀ n, ∫⁻ ω, g (X n ω) ∂P = 1)
    (hlim : Tendsto (fun K => ∫⁻ ω in τ.cont K, stoppedProd X g K ω ∂P) atTop (𝓝 0)) :
    ∫⁻ ω in {ω | τ.stopTime ω ≠ ⊤}, stoppedProd X g (τ.stopIndex ω) ω ∂P = 1 := by
  have hU : {ω | τ.stopTime ω ≠ ⊤} = ⋃ K, (τ.cont K)ᶜ := by
    ext ω; simp [stopTime_eq_top_iff]
  have hdir : Directed (· ⊆ ·) fun K => (τ.cont K)ᶜ :=
    Monotone.directed_le fun _ _ h => Set.compl_subset_compl.2 (τ.antitone_cont h)
  rw [hU, setLIntegral_iUnion_of_directed _ hdir]
  set a := fun K => ∫⁻ ω in (τ.cont K)ᶜ, stoppedProd X g (τ.stopIndex ω) ω ∂P
  set b := fun K => ∫⁻ ω in τ.cont K, stoppedProd X g K ω ∂P
  have hab : ∀ K, a K + b K = 1 := fun K => by
    rw [← τ.lintegral_prod_stopMin_split hX g K, τ.lintegral_prod_stopMin hX hind hg hg1 K]
  have hb1 : ∀ K, b K ≠ ⊤ := fun K =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self (hab K))
  have ha : ∀ K, a K = 1 - b K := fun K => ENNReal.eq_sub_of_add_eq (hb1 K) (hab K)
  have htend : Tendsto a atTop (𝓝 1) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hlim
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h
    exact h.congr fun K => (ha K).symm
  refine le_antisymm (iSup_le fun K => ?_) (le_of_tendsto' htend fun K => le_iSup a K)
  exact le_of_le_of_eq le_self_add (hab K)

end StoppingRule
end Probability
end ExperimentLib
