module

public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Mathlib.Probability.Independence.Basic

/-!
# Independence of blocks of exposures under a finite design

Under a finite design, two blocks of a family of random elements `Xᵢ` (exposures, say) are
independent when their joint pmf factorizes:
`Pr(X_A = a, X_B = b) = Pr(X_A = a) Pr(X_B = b)` for all values `a`, `b`. This is the
independence that dependency-graph conditions ask for (for example Condition 5 of
[aronow2017], read as a dependency graph). This file derives the two forms that proofs use:
expectations of functions of the two blocks factorize, and real-valued functions of the blocks
are independent in the sense of Mathlib's `IndepFun` under the design measure, the form that
Causalean's dependency-graph central limit theorem asks for.

## Main definitions

* `ReadsBlock X A g`: the statistic `g` depends only on `(Xᵢ)_{i ∈ A}`.

## Main results

* `E_mul_eq_of_pmf_factor`: if the pmf of `(X_A, X_B)` factorizes, `E[g h] = E g · E h` for
  every `g` reading `A` and `h` reading `B`.
* `indepFun_toMeasure_of_E_mul`: expectation factorization for all functions of `F` and `G`
  gives `IndepFun F G` under `D.toMeasure`.
* `indepFun_blocks_of_pmf_factor`: the tuples `(Yₖ)_{k ∈ A}` and `(Yₖ)_{k ∈ B}` of real
  statistics, each reading its own unit's `Xₖ`, are independent under `D.toMeasure`.

## References

* [aronow2017]
-/

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {Ω ι Δ : Type*} [Fintype Ω]

/-- [The statistic `g` reads only the block `A`](goal) of [a family `X`](hyp:X): it takes the
same value at two assignments where `Xᵢ` agrees for every `i ∈ A`. -/
def ReadsBlock {β : Type*} (X : ι → Ω → Δ) (A : Finset ι) (g : Ω → β) : Prop :=
  ∀ z z', (∀ i ∈ A, X i z = X i z') → g z = g z'

variable [DecidableEq Δ]

/-- The probability of the `S`-class of `w` is at least the mass of `w`. -/
lemma p_le_Pr_agree (D : FiniteDesign Ω) (X : ι → Ω → Δ) (S : Finset ι) (w : Ω) :
    D.p w ≤ D.Pr (fun z => ∀ i ∈ S, X i z = X i w) := by
  classical
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  have h := Finset.single_le_sum
    (f := fun z => D.p z * (if ∀ i ∈ S, X i z = X i w then (1 : ℝ) else 0))
    (fun z _ => mul_nonneg (D.p_nonneg z) (by split_ifs <;> norm_num)) (mem_univ w)
  simpa using h

/-- Averaging a statistic that reads `S` over the `S`-class of `z`, with weights `p_w/P(class)`,
returns its value at `z`, when `z` has positive mass. -/
lemma sum_div_Pr_agree (D : FiniteDesign Ω) (X : ι → Ω → Δ) (S : Finset ι) (g : Ω → ℝ)
    (hg : ReadsBlock X S g) (z : Ω) (hz : 0 < D.p z) :
    ∑ w, D.p w / D.Pr (fun u => ∀ i ∈ S, X i u = X i w)
      * (if ∀ i ∈ S, X i z = X i w then (1 : ℝ) else 0) * g w = g z := by
  classical
  have hPz : 0 < D.Pr (fun u => ∀ i ∈ S, X i u = X i z) := hz.trans_le (p_le_Pr_agree D X S z)
  have hterm : ∀ w, D.p w / D.Pr (fun u => ∀ i ∈ S, X i u = X i w)
      * (if ∀ i ∈ S, X i z = X i w then (1 : ℝ) else 0) * g w
      = g z / D.Pr (fun u => ∀ i ∈ S, X i u = X i z)
        * (D.p w * (if ∀ i ∈ S, X i w = X i z then (1 : ℝ) else 0)) := by
    intro w
    by_cases hw : ∀ i ∈ S, X i z = X i w
    · have hw' : ∀ i ∈ S, X i w = X i z := fun i hi => (hw i hi).symm
      have hP : D.Pr (fun u => ∀ i ∈ S, X i u = X i w)
          = D.Pr (fun u => ∀ i ∈ S, X i u = X i z) :=
        D.Pr_congr _ _ fun u => ⟨fun h i hi => (h i hi).trans (hw i hi).symm,
          fun h i hi => (h i hi).trans (hw i hi)⟩
      rw [if_pos hw, if_pos hw', hP,
        hg w z hw']
      ring
    · have hw' : ¬ ∀ i ∈ S, X i w = X i z := fun h => hw fun i hi => (h i hi).symm
      rw [if_neg hw, if_neg hw']
      ring
  rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.mul_sum]
  have e : ∑ w, D.p w * (if ∀ i ∈ S, X i w = X i z then (1 : ℝ) else 0)
      = D.Pr (fun u => ∀ i ∈ S, X i u = X i z) := rfl
  rw [e]
  field_simp

/-- **Block independence factorizes expectations.** Under [a finite design](hyp:D), suppose
[the joint pmf of the blocks `(Xᵢ)_{i ∈ A}` and `(Xⱼ)_{j ∈ B}` factorizes](hyp:hind). Then for
[a statistic `g` reading `A`](hyp:hg) and [a statistic `h` reading `B`](hyp:hh),
[`E[g h] = E g · E h`](goal). -/
theorem E_mul_eq_of_pmf_factor (D : FiniteDesign Ω) (X : ι → Ω → Δ) (A B : Finset ι)
    (hind : ∀ a b : ι → Δ, D.Pr (fun z => (∀ i ∈ A, X i z = a i) ∧ ∀ j ∈ B, X j z = b j)
      = D.Pr (fun z => ∀ i ∈ A, X i z = a i) * D.Pr (fun z => ∀ j ∈ B, X j z = b j))
    {g h : Ω → ℝ} (hg : ReadsBlock X A g) (hh : ReadsBlock X B h) :
    D.E (fun z => g z * h z) = D.E g * D.E h := by
  classical
  set PA : Ω → ℝ := fun w => D.Pr (fun u => ∀ i ∈ A, X i u = X i w) with hPA
  set PB : Ω → ℝ := fun w => D.Pr (fun u => ∀ j ∈ B, X j u = X j w) with hPB
  set IA : Ω → Ω → ℝ := fun z w => if ∀ i ∈ A, X i z = X i w then (1 : ℝ) else 0 with hIA
  set IB : Ω → Ω → ℝ := fun z w => if ∀ j ∈ B, X j z = X j w then (1 : ℝ) else 0 with hIB
  have hjoint : ∀ w w', ∑ z, D.p z * (IA z w * IB z w') = PA w * PB w' := by
    intro w w'
    rw [← hind (fun i => X i w) (fun j => X j w')]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hIA, hIB, FiniteDesign.ind, ite_zero_mul_ite_zero, mul_one]
  set T : Ω → Ω → Ω → ℝ := fun w w' z =>
    D.p z * ((D.p w / PA w * IA z w * g w) * (D.p w' / PB w' * IB z w' * h w')) with hT
  have hkey : ∀ w w', D.p w * g w * (D.p w' * h w') = ∑ z, T w w' z := by
    intro w w'
    have e : ∑ z, T w w' z
        = D.p w / PA w * (D.p w' / PB w') * g w * h w' * ∑ z, D.p z * (IA z w * IB z w') := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by simp only [hT]; ring
    rw [e, hjoint]
    have hA := p_le_Pr_agree D X A w
    have hB := p_le_Pr_agree D X B w'
    rcases (D.p_nonneg w).lt_or_eq with hw | hw
    · rcases (D.p_nonneg w').lt_or_eq with hw' | hw'
      · have h1 : PA w ≠ 0 := (hw.trans_le hA).ne'
        have h2 : PB w' ≠ 0 := (hw'.trans_le hB).ne'
        field_simp
      · rw [← hw']; ring
    · rw [← hw]; ring
  have hEE : D.E g * D.E h = ∑ w, ∑ w', D.p w * g w * (D.p w' * h w') := by
    unfold FiniteDesign.E
    rw [Finset.sum_mul_sum]
  rw [hEE]
  simp_rw [hkey]
  have hswap : ∑ w, ∑ w', ∑ z, T w w' z = ∑ z, ∑ w, ∑ w', T w w' z := by
    calc ∑ w, ∑ w', ∑ z, T w w' z = ∑ w, ∑ z, ∑ w', T w w' z :=
          Finset.sum_congr rfl fun w _ => Finset.sum_comm
      _ = ∑ z, ∑ w, ∑ w', T w w' z := Finset.sum_comm
  rw [hswap]
  unfold FiniteDesign.E
  refine (Finset.sum_congr rfl fun z _ => ?_).symm
  rcases (D.p_nonneg z).lt_or_eq with hz | hz
  · have e : ∑ w, ∑ w', T w w' z
        = D.p z * ((∑ w, D.p w / PA w * IA z w * g w) * ∑ w', D.p w' / PB w' * IB z w' * h w') := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
    rw [e, sum_div_Pr_agree D X A g hg z hz, sum_div_Pr_agree D X B h hh z hz]
  · simp [hT, ← hz]

/-- **Independence from factorized expectations.** Under [a finite design](hyp:D) on a space
whose singletons are measurable, if [`E[u v] = E u · E v` for every statistic `u` that is a
function of `F` and every `v` that is a function of `G`](hyp:h), then [`F` and `G` are
independent under the design measure](goal). -/
theorem indepFun_toMeasure_of_E_mul [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (D : FiniteDesign Ω) {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (F : Ω → β) (G : Ω → γ)
    (h : ∀ u v : Ω → ℝ, (∀ z z', F z = F z' → u z = u z') →
      (∀ z z', G z = G z' → v z = v z') → D.E (fun z => u z * v z) = D.E u * D.E v) :
    IndepFun F G D.toMeasure := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have key : D.toMeasure.real (F ⁻¹' s ∩ G ⁻¹' t)
      = D.toMeasure.real (F ⁻¹' s) * D.toMeasure.real (G ⁻¹' t) := by
    have e1 : F ⁻¹' s ∩ G ⁻¹' t = {z | F z ∈ s ∧ G z ∈ t} := rfl
    have e2 : F ⁻¹' s = {z | F z ∈ s} := rfl
    have e3 : G ⁻¹' t = {z | G z ∈ t} := rfl
    rw [e1, e2, e3, D.toMeasure_real_setOf, D.toMeasure_real_setOf, D.toMeasure_real_setOf]
    have hm := h (FiniteDesign.ind fun z => F z ∈ s) (FiniteDesign.ind fun z => G z ∈ t)
      (fun z z' hz => by simp [FiniteDesign.ind, hz])
      (fun z z' hz => by simp [FiniteDesign.ind, hz])
    unfold FiniteDesign.Pr
    rw [← hm]
    exact D.E_congr fun z => by
      unfold FiniteDesign.ind
      by_cases h1 : F z ∈ s <;> by_cases h2 : G z ∈ t <;> simp [h1, h2]
  simp only [measureReal_def] at key
  rw [← ENNReal.toReal_mul] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp key

/-- **Independent blocks of unit statistics.** Under [a finite design](hyp:D) where [the joint
pmf of the blocks `(Xᵢ)_{i ∈ A}` and `(Xⱼ)_{j ∈ B}` factorizes](hyp:hind), let [`Yₖ` be real
statistics, each reading only `Xₖ`](hyp:Y,hY). Then [the tuples `(Yₖ)_{k ∈ A}` and
`(Yₖ)_{k ∈ B}` are independent under the design measure](goal). -/
theorem indepFun_blocks_of_pmf_factor [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (D : FiniteDesign Ω) (X : ι → Ω → Δ) (A B : Finset ι)
    (hind : ∀ a b : ι → Δ, D.Pr (fun z => (∀ i ∈ A, X i z = a i) ∧ ∀ j ∈ B, X j z = b j)
      = D.Pr (fun z => ∀ i ∈ A, X i z = a i) * D.Pr (fun z => ∀ j ∈ B, X j z = b j))
    (Y : ι → Ω → ℝ) (hY : ∀ k, ReadsBlock X {k} (Y k)) :
    IndepFun (fun z (k : A) => Y k z) (fun z (k : B) => Y k z) D.toMeasure :=
  indepFun_toMeasure_of_E_mul D _ _ fun u v hu hv =>
    E_mul_eq_of_pmf_factor D X A B hind
      (fun z z' hz => hu z z' (funext fun k => hY k z z' fun i hi => by
        rw [Finset.mem_singleton.mp hi]; exact hz k k.2))
      (fun z z' hz => hv z z' (funext fun k => hY k z z' fun i hi => by
        rw [Finset.mem_singleton.mp hi]; exact hz k k.2))

end ExperimentLib.Statistics.DesignBased
