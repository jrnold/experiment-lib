/-
Faridani & Leung (arXiv 2609.08335 v1), Lemma B.5: the local-dependence Wasserstein bound, from
PaperLib's version of Ross (2011).

* `IsDependencyGraph`: the paper's dependency graphs.
* `wassersteinEDist_dependencyGraph_le`: Lemma B.5. PaperLib's
  `wassersteinEDist_one_localDependence_variance_le` bounds the distance for summands `ξᵢ` with
  `Var(∑ξᵢ) = 1` by `√(2/π)·√Var(∑ᵢ ξᵢηᵢ) + ∑ᵢ E|ξᵢηᵢ²|`, where `ηᵢ` sums `ξ` over the neighbours of
  `i`. With `ξᵢ = Zᵢ/σ` the first term is the paper's second term, and expanding `ηᵢ²` bounds the
  second by the paper's triple sum.
-/
module

public import PaperLib.Probability.SteinMethod.LocalDependence

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib.FaridaniLeung

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- [`A` is a dependency graph for `Z`](goal) under [the law `P`](hyp:P): for [the
variables](hyp:Z) and [the relation](hyp:A), whenever no element of `S₁` is related to an element of
`S₂`, the families `(Zₖ)_{k ∈ S₁}` and `(Zₗ)_{l ∈ S₂}` are independent. Taking `S₁ = S₂ = {i}` shows
that `A i i` holds unless `Zᵢ` is independent of itself. -/
def IsDependencyGraph (P : Measure Ω) (Z : ι → Ω → ℝ) (A : ι → ι → Prop) : Prop :=
  ∀ S₁ S₂ : Finset ι, (∀ k ∈ S₁, ∀ l ∈ S₂, ¬ A k l) →
    IndepFun (fun ω (k : S₁) => Z k ω) (fun ω (l : S₂) => Z l ω) P

omit [Fintype ι] in
lemma integrable_abs_triple {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (h4 : ∀ i, MemLp (Z i) 4 P) (i j k : ι) :
    Integrable (fun ω => |Z i ω * Z j ω * Z k ω|) P := by
  have h : ∀ i, Integrable (fun ω => Z i ω ^ 4) P := fun i => by
    have := (h4 i).integrable_norm_pow (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    change ‖Z i ω‖ ^ 4 = Z i ω ^ 4
    rw [Real.norm_eq_abs, show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, pow_mul]
  refine Integrable.mono' (((h i).add (h j)).add ((h k).add (integrable_const 1)))
    (continuous_abs.measurable.comp (((hZ i).mul (hZ j)).mul (hZ k))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Z i ω * Z j ω - Z k ω), sq_nonneg (Z i ω * Z j ω + Z k ω),
    sq_nonneg (Z i ω ^ 2 - Z j ω ^ 2), sq_nonneg (Z k ω ^ 2 - 1), sq_nonneg (Z i ω ^ 2),
    sq_nonneg (Z j ω ^ 2), sq_nonneg (Z k ω ^ 2)]

/-- **Lemma B.5.** Let [`A` be a dependency graph](hyp:hA) for [measurable](hyp:hZ) variables `Zᵢ`
with [finite fourth moments](hyp:h4) and [mean zero](hyp:h0), and let [`σ > 0`](hyp:hσ) be [the
standard deviation of `∑ᵢ Zᵢ`](hyp:hvar). Then [the Wasserstein distance between the law of
`∑ᵢ Zᵢ/σ` and the standard normal law is at most
`σ⁻³∑ᵢⱼₖ E|ZᵢZⱼZₖ|AᵢⱼAᵢₖ + √2/(√π σ²)·Var(∑ᵢⱼ ZᵢZⱼAᵢⱼ)^{1/2}`](goal). -/
theorem wassersteinEDist_dependencyGraph_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → ℝ} {A : ι → ι → Prop} [DecidableRel A] (hZ : ∀ i, Measurable (Z i))
    (hA : IsDependencyGraph P Z A) (h4 : ∀ i, MemLp (Z i) 4 P) (h0 : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : variance (fun ω => ∑ i, Z i ω) P = σ ^ 2) :
    TauCeti.wassersteinEDist 1 (P.map fun ω => (∑ i, Z i ω) / σ) (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (1 / σ ^ 3 * ∑ i, ∑ j, ∑ k, (∫ ω, |Z i ω * Z j ω * Z k ω| ∂P) *
            (if A i j then 1 else 0) * (if A i k then 1 else 0)
          + √2 / (√Real.pi * σ ^ 2) *
            √(variance (fun ω => ∑ i, ∑ j, Z i ω * Z j ω * (if A i j then 1 else 0)) P)) := by
  classical
  set ξ : ι → Ω → ℝ := fun i ω => Z i ω / σ with hξ
  set N : ι → Finset ι := fun i => univ.filter (A i) with hN
  have hLD : IsLocalDependencyNeighborhood P ξ N := by
    rw [isLocalDependencyNeighborhood_iff_compl]
    refine ⟨fun i => (hZ i).div_const σ, fun i => ?_⟩
    have hi := hA {i} (N i)ᶜ (by
      intro k hk l hl
      rw [Finset.mem_singleton] at hk
      subst hk
      simpa [hN] using hl)
    have hπ : Measurable fun v : ({i} : Finset ι) → ℝ => v ⟨i, Finset.mem_singleton_self i⟩ :=
      measurable_pi_apply _
    have hφ : Measurable fun v : ({i} : Finset ι) → ℝ => v ⟨i, Finset.mem_singleton_self i⟩ / σ :=
      hπ.div_const σ
    have hψ : Measurable fun v : ((N i)ᶜ : Finset ι) → ℝ => ∑ l, v l / σ :=
      Finset.measurable_sum _ fun l _ => by
        have hl : Measurable fun v : ((N i)ᶜ : Finset ι) → ℝ => v l := measurable_pi_apply l
        exact hl.div_const σ
    have hc := hi.comp hφ hψ
    have e : (fun ω => ∑ j ∈ (N i)ᶜ, ξ j ω)
        = (fun v : ((N i)ᶜ : Finset ι) → ℝ => ∑ l, v l / σ) ∘ fun ω l => Z l ω := by
      funext ω
      exact (Finset.sum_coe_sort (N i)ᶜ fun j => Z j ω / σ).symm
    rw [e]
    exact hc
  have hξ4 : ∀ i, MemLp (ξ i) 4 P := fun i => by
    have := (h4 i).const_mul σ⁻¹
    refine this.congr_norm ((hZ i).div_const σ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    simp [hξ, div_eq_inv_mul]
  have hξ0 : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i => by
    simp only [hξ, integral_div, h0 i, zero_div]
  have hsum : ∀ ω, ∑ i, ξ i ω = (∑ i, Z i ω) / σ := fun ω => (Finset.sum_div _ _ _).symm
  have hint : ∀ i, Integrable (Z i) P := fun i => (h4 i).integrable (by norm_num)
  have hS0 : ∫ ω, ∑ i, Z i ω ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ => hint i]; simp [h0]
  have hSm : Measurable fun ω => ∑ i, Z i ω := Finset.measurable_sum _ fun i _ => hZ i
  have hone : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1 := by
    rw [variance_of_integral_eq_zero hSm.aemeasurable hS0] at hvar
    simp only [hsum, div_pow, integral_div, hvar]
    exact div_self (by positivity)
  have key := wassersteinEDist_one_localDependence_variance_le hLD hξ4 hξ0 hone
  simp only [hsum] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hloc : ∀ i ω, localDepNeighborhoodSum N ξ i ω
      = (∑ j, Z j ω * (if A i j then 1 else 0)) / σ := by
    intro i ω
    rw [localDepNeighborhoodSum_apply, Finset.sum_div, hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hξ]
  -- the variance term
  have hV : √(variance (fun ω => ∑ i, ξ i ω * localDepNeighborhoodSum N ξ i ω) P)
      = 1 / σ ^ 2 *
        √(variance (fun ω => ∑ i, ∑ j, Z i ω * Z j ω * (if A i j then 1 else 0)) P) := by
    have e : (fun ω => ∑ i, ξ i ω * localDepNeighborhoodSum N ξ i ω)
        = fun ω => 1 / σ ^ 2 * ∑ i, ∑ j, Z i ω * Z j ω * (if A i j then 1 else 0) := by
      funext ω
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hloc, hξ]
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      field_simp
    rw [e, variance_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  -- the third-moment term
  have hT : ∑ i, ∫ ω, |ξ i ω * localDepNeighborhoodSum N ξ i ω ^ 2| ∂P
      ≤ 1 / σ ^ 3 * ∑ i, ∑ j, ∑ k, (∫ ω, |Z i ω * Z j ω * Z k ω| ∂P) *
          (if A i j then 1 else 0) * (if A i k then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hI : ∀ j k, Integrable (fun ω => |Z i ω * Z j ω * Z k ω| *
        (if A i j then 1 else 0) * (if A i k then 1 else 0)) P := fun j k =>
      ((integrable_abs_triple hZ h4 i j k).mul_const _).mul_const _
    have hbound : ∀ ω, |ξ i ω * localDepNeighborhoodSum N ξ i ω ^ 2|
        ≤ 1 / σ ^ 3 * ∑ j, ∑ k, |Z i ω * Z j ω * Z k ω| *
          (if A i j then 1 else 0) * (if A i k then 1 else 0) := by
      intro ω
      have e : ξ i ω * localDepNeighborhoodSum N ξ i ω ^ 2
          = 1 / σ ^ 3 * ∑ j, ∑ k, Z i ω * Z j ω * Z k ω *
            (if A i j then 1 else 0) * (if A i k then 1 else 0) := by
        have e2 : ∑ j, ∑ k, Z i ω * Z j ω * Z k ω *
            (if A i j then 1 else 0) * (if A i k then 1 else 0)
            = Z i ω * (∑ j, Z j ω * (if A i j then 1 else 0)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hloc, e2, hξ]
        field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / σ ^ 3)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      split_ifs <;> simp
    calc _ ≤ ∫ ω, 1 / σ ^ 3 * ∑ j, ∑ k, |Z i ω * Z j ω * Z k ω| *
          (if A i j then 1 else 0) * (if A i k then 1 else 0) ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            ((integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
              hI j k).const_mul _) (Filter.Eventually.of_forall hbound)
      _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ =>
            integrable_finsetSum _ fun k _ => hI j k]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun k _ => hI j k]
          exact Finset.sum_congr rfl fun k _ => by rw [integral_mul_const, integral_mul_const]
  rw [hV]
  have hc : √(2 / Real.pi) = √2 / √Real.pi := Real.sqrt_div (by norm_num) _
  rw [hc, add_comm]
  refine add_le_add hT (le_of_eq ?_)
  have : √Real.pi ≠ 0 := by positivity
  field_simp

end ExperimentLib.FaridaniLeung
