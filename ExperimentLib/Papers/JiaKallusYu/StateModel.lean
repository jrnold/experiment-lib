/-
Jia, Kallus & Yu (arXiv:2312.15574v6), Section 2.1 and Lemma 2, over an arbitrary measurable
state space: the Markov state model, the total variation distance, and what rapid mixing gives.

* `dTV`: the paper's total variation distance `sup_B |μ(B) − ν(B)|` (half of Mathlib's `tvDist`,
  which is the total variation norm of `μ − ν`). `abs_integral_sub_le_dTV`: integrals of a
  `[0, 1]`-valued function differ by at most `dTV`. `dTV_comp_le`: data processing.
* `StateModel S St`: initial laws, transition kernels that depend on the current treatments only
  through `nb i` (Assumption 3), and outcome functions in `[0, 1]` that depend on them only
  through `nb i` (Assumption 1). `Contraction ρ` is Assumption 4 (rapid mixing) with
  `ρ = e^{−1/t_mix}`.
* `law D i w n`: the law of the state of unit `i` after `n` transitions. The 0-indexed round `t`
  has state `t + 1`; state 0 is the initial one.
* `dTV_law_le`, `dTV_outcome_le` (Lemma 2), `dTV_law_init_le`, `abs_mean_init_le`,
  `abs_E_mean_init_le` (Proposition 1, first part).
* `trans`: the kernel of `k` consecutive transitions, with `dTV_trans_le`.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Markov
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace JiaKallusYu

/-! ### Total variation distance -/

section TotalVariation

variable {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- The paper's [total variation distance `sup_B |μ(B) − ν(B)|`](goal). -/
noncomputable def dTV (μ ν : Measure 𝓧) : ℝ :=
  ⨆ B : {B : Set 𝓧 // MeasurableSet B}, |μ.real B - ν.real B|

lemma dTV_nonneg (μ ν : Measure 𝓧) : 0 ≤ dTV μ ν := Real.iSup_nonneg fun _ => abs_nonneg _

lemma dTV_self (μ : Measure 𝓧) : dTV μ μ = 0 := by simp [dTV]

lemma dTV_le {μ ν : Measure 𝓧} {c : ℝ} (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ c) :
    dTV μ ν ≤ c := by
  have : Nonempty {B : Set 𝓧 // MeasurableSet B} := ⟨⟨∅, .empty⟩⟩
  exact ciSup_le fun B => h B.1 B.2

lemma abs_real_sub_le_one (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : Set 𝓧) : |μ.real B - ν.real B| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := B),
    measureReal_nonneg (μ := ν) (s := B), measureReal_le_one (μ := μ) (s := B),
    measureReal_le_one (μ := ν) (s := B)]

lemma dTV_le_one (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dTV μ ν ≤ 1 := dTV_le fun B _ => abs_real_sub_le_one μ ν B

lemma abs_real_sub_le_dTV (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : Set 𝓧} (hB : MeasurableSet B) : |μ.real B - ν.real B| ≤ dTV μ ν :=
  le_ciSup (f := fun B : {B : Set 𝓧 // MeasurableSet B} => |μ.real B - ν.real B|)
    ⟨1, by rintro _ ⟨B, rfl⟩; exact abs_real_sub_le_one μ ν B⟩ ⟨B, hB⟩

lemma integrable_of_mem_unit {μ : Measure 𝓧} [IsFiniteMeasure μ] {g : 𝓧 → ℝ} (hg : Measurable g)
    (h01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : Integrable g μ :=
  .of_bound hg.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2)

/-- For [a measurable function with values in `[0, 1]`](hyp:hg,h01), [its integrals against two
probability measures differ by at most their total variation distance](goal) (layer cake). -/
lemma abs_integral_sub_le_dTV (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : 𝓧 → ℝ} (hg : Measurable g) (h01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ dTV μ ν := by
  have hi : ∀ ξ : Measure 𝓧, IsProbabilityMeasure ξ →
      IntegrableOn (fun t : ℝ => ξ.real {a | t ≤ g a}) (Set.Ioc 0 1) := by
    intro ξ _
    have hanti : Antitone fun t : ℝ => ξ.real {a | t ≤ g a} := fun s t hst =>
      measureReal_mono fun a (ha : t ≤ g a) => hst.trans ha
    refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1 (.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hcake : ∀ ξ : Measure 𝓧, IsProbabilityMeasure ξ →
      ∫ x, g x ∂ξ = ∫ t in Set.Ioc (0 : ℝ) 1, ξ.real {a | t ≤ g a} := fun ξ _ =>
    (integrable_of_mem_unit hg h01).integral_eq_integral_Ioc_meas_le
      (.of_forall fun x => (h01 x).1) (.of_forall fun x => (h01 x).2)
  rw [hcake μ inferInstance, hcake ν inferInstance,
    ← integral_sub (hi μ inferInstance) (hi ν inferInstance), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := dTV μ ν) (by simp) fun t _ => ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact abs_real_sub_le_dTV μ ν (hg measurableSet_Ici)
  · simp

lemma comp_real_apply (μ : Measure 𝓧) [IsProbabilityMeasure μ] (Q : Kernel 𝓧 𝓨) [IsMarkovKernel Q]
    {B : Set 𝓨} (hB : MeasurableSet B) : (Q ∘ₘ μ).real B = ∫ x, (Q x).real B ∂μ := by
  rw [measureReal_def, Measure.bind_apply hB Q.aemeasurable]
  exact (integral_toReal (Q.measurable_coe hB).aemeasurable
    (.of_forall fun x => measure_lt_top _ _)).symm

/-- **Data processing.** [Passing two probability measures through a Markov kernel does not
increase their total variation distance](goal). -/
lemma dTV_comp_le (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : Kernel 𝓧 𝓨) [IsMarkovKernel Q] : dTV (Q ∘ₘ μ) (Q ∘ₘ ν) ≤ dTV μ ν :=
  dTV_le fun B hB => by
    rw [comp_real_apply μ Q hB, comp_real_apply ν Q hB]
    exact abs_integral_sub_le_dTV μ ν (Q.measurable_coe hB).ennreal_toReal
      fun x => ⟨measureReal_nonneg, measureReal_le_one⟩

end TotalVariation

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

/-- The paper's [state model](goal) over [a setting](hyp:S), on [a measurable state
space](hyp:St): [initial laws](hyp:init,init_prob), [Markov transition kernels that depend on
the current treatments only through the neighbourhood](hyp:P,P_markov,P_local) (Assumption 3)
and [measurable outcome functions in `[0, 1]` that depend on them only through the
neighbourhood](hyp:μ,μ_meas,μ_mem,μ_local) (Assumption 1). -/
structure StateModel (S : Setup U K) (St : Type*) [MeasurableSpace St] where
  /-- The law of the initial state `S_{i0}` of each unit. -/
  init : U → Measure St
  init_prob : ∀ i, IsProbabilityMeasure (init i)
  /-- The kernel from state `n` to state `n + 1` of each unit, given the treatments of the
  0-indexed round `n`. -/
  P : U → ℕ → (U → Bool) → Kernel St St
  P_markov : ∀ i n v, IsMarkovKernel (P i n v)
  P_local : ∀ i n v v', (∀ j ∈ S.nb i, v j = v' j) → P i n v = P i n v'
  /-- The mean outcome of each unit-round given the round's treatments and the state. -/
  μ : U → Fin S.T → (U → Bool) → St → ℝ
  μ_meas : ∀ i t v, Measurable (μ i t v)
  μ_mem : ∀ i t v s, 0 ≤ μ i t v s ∧ μ i t v s ≤ 1
  μ_local : ∀ i t v v', (∀ j ∈ S.nb i, v j = v' j) → μ i t v = μ i t v'

namespace StateModel

variable {S : Setup U K} {St : Type*} [MeasurableSpace St] (Q : StateModel S St)

instance (i : U) : IsProbabilityMeasure (Q.init i) := Q.init_prob i
instance (i : U) (n : ℕ) (v : U → Bool) : IsMarkovKernel (Q.P i n v) := Q.P_markov i n v

/-- **Rapid mixing** (Assumption 4) with [rate `ρ = e^{−1/t_mix}`](hyp:ρ): [one transition
contracts the total variation distance by `ρ`](goal). -/
def Contraction (ρ : ℝ) : Prop :=
  ∀ i n v (f g : Measure St), IsProbabilityMeasure f → IsProbabilityMeasure g →
    dTV (Q.P i n v ∘ₘ f) (Q.P i n v ∘ₘ g) ≤ ρ * dTV f g

/-- The [law of the state of unit `i` after `n` transitions](goal) given [`W = w`](hyp:w), from
[initial laws](hyp:D). -/
noncomputable def law (D : U → Measure St) (i : U) (w : U → Fin S.T → Bool) : ℕ → Measure St
  | 0 => D i
  | n + 1 => Q.P i n (Markov.col w n) ∘ₘ law D i w n

lemma law_prob {D : U → Measure St} (hD : ∀ i, IsProbabilityMeasure (D i)) (i : U)
    (w : U → Fin S.T → Bool) : ∀ n, IsProbabilityMeasure (Q.law D i w n)
  | 0 => hD i
  | n + 1 => by have := law_prob hD i w n; simp only [law]; infer_instance

/-- The [conditional mean outcome `E[Y_{it} | W = w]`](goal). -/
noncomputable def mean (D : U → Measure St) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) : ℝ :=
  ∫ s, Q.μ i t (Markov.col w t.val) s ∂Q.law D i w (t.val + 1)

/-- [The state law depends only on the treatments of `nb i` before it](goal). -/
lemma law_congr (D : U → Measure St) (i : U) {w w' : U → Fin S.T → Bool} :
    ∀ n, (∀ j ∈ S.nb i, ∀ s : Fin S.T, s.val < n → w j s = w' j s) →
      Q.law D i w n = Q.law D i w' n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [law]
      rw [law_congr D i n (fun j hj s hs => h j hj s (by omega)),
        Q.P_local i n _ _ (Markov.col_agree fun j hj s hs => h j hj s (by omega))]

/-- **Lemma 2, for state laws.** Under [rapid mixing with rate `ρ ≥ 0`](hyp:hρ,hc), if
[`w`, `w'` agree on `nb i × [n − m, n]`](hyp:h) then [the laws of the states of round `n` are
within `ρ^m`](goal). -/
theorem dTV_law_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Q.Contraction ρ) {D : U → Measure St}
    (hD : ∀ i, IsProbabilityMeasure (D i)) (i : U) (w w' : U → Fin S.T → Bool) :
    ∀ m n, (∀ j ∈ S.nb i, ∀ s : Fin S.T, n - m ≤ s.val → s.val ≤ n → w j s = w' j s) →
      dTV (Q.law D i w (n + 1)) (Q.law D i w' (n + 1)) ≤ ρ ^ m
  | 0, n, _ => by
      have := Q.law_prob hD i w (n + 1)
      have := Q.law_prob hD i w' (n + 1)
      rw [pow_zero]; exact dTV_le_one _ _
  | m + 1, 0, h => by
      rw [Q.law_congr D i (0 + 1) (fun j hj s hs => h j hj s (by omega) (by omega)), dTV_self]
      positivity
  | m + 1, n + 1, h => by
      have h1 := Q.law_prob hD i w (n + 1)
      have h2 := Q.law_prob hD i w' (n + 1)
      rw [law, law, Q.P_local i (n + 1) _ _
        (Markov.col_agree fun j hj s hs => h j hj s (by omega) hs.le)]
      calc _ ≤ ρ * dTV (Q.law D i w (n + 1)) (Q.law D i w' (n + 1)) := hc _ _ _ _ _ h1 h2
        _ ≤ ρ * ρ ^ m := mul_le_mul_of_nonneg_left
            (dTV_law_le hρ hc hD i w w' m n fun j hj s hs1 hs2 => h j hj s (by omega) (by omega)) hρ
        _ = ρ ^ (m + 1) := by ring

/-- **Lemma 2 (decaying temporal interference).** Let [the conditional law of `Y_{it}` given the
state and the current treatments be a Markov kernel `η` that depends on the treatments only
through `nb i`](hyp:η,hη). Under [rapid mixing with rate `ρ ≥ 0`](hyp:hρ,hc), if [`w`, `w'` agree
on `nb i × [t − m, t]`](hyp:h), then [the laws of `Y_{it}` given `W = w` and `W = w'` are within
`ρ^m`](goal) in total variation. -/
theorem dTV_outcome_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Q.Contraction ρ) (i : U) (t : Fin S.T)
    (η : (U → Bool) → Kernel St ℝ) [∀ v, IsMarkovKernel (η v)]
    (hη : ∀ v v', (∀ j ∈ S.nb i, v j = v' j) → η v = η v') (m : ℕ) (w w' : U → Fin S.T → Bool)
    (h : ∀ j ∈ S.nb i, ∀ s : Fin S.T, t.val - m ≤ s.val → s.val ≤ t.val → w j s = w' j s) :
    dTV (η (Markov.col w t.val) ∘ₘ Q.law Q.init i w (t.val + 1))
      (η (Markov.col w' t.val) ∘ₘ Q.law Q.init i w' (t.val + 1)) ≤ ρ ^ m := by
  have := Q.law_prob Q.init_prob i w (t.val + 1)
  have := Q.law_prob Q.init_prob i w' (t.val + 1)
  rw [hη _ _ (Markov.col_agree fun j hj s hs => h j hj s (by omega) hs.le)]
  exact (dTV_comp_le _ _ _).trans (Q.dTV_law_le hρ hc Q.init_prob i w w' m t.val h)

/-- [Conditional means move by at most `ρ^m`](goal) between treatment paths that [agree on
`nb i × [t − m, t]`](hyp:h). -/
theorem abs_mean_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Q.Contraction ρ) {D : U → Measure St}
    (hD : ∀ i, IsProbabilityMeasure (D i)) (i : U) (t : Fin S.T) (m : ℕ)
    (w w' : U → Fin S.T → Bool)
    (h : ∀ j ∈ S.nb i, ∀ s : Fin S.T, t.val - m ≤ s.val → s.val ≤ t.val → w j s = w' j s) :
    |Q.mean D i t w - Q.mean D i t w'| ≤ ρ ^ m := by
  have := Q.law_prob hD i w (t.val + 1)
  have := Q.law_prob hD i w' (t.val + 1)
  unfold mean
  rw [Q.μ_local i t _ _ (Markov.col_agree fun j hj s hs => h j hj s (by omega) hs.le)]
  exact (abs_integral_sub_le_dTV _ _ (Q.μ_meas i t _) (Q.μ_mem i t _)).trans
    (Q.dTV_law_le hρ hc hD i w w' m t.val h)

/-- **Proposition 1, first part, for state laws.** Under [rapid mixing with rate
`ρ ≥ 0`](hyp:hρ,hc), [two initial laws give states within `ρⁿ d_TV(D_i, D'_i)` after `n`
transitions](goal). -/
theorem dTV_law_init_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Q.Contraction ρ) {D D' : U → Measure St}
    (hD : ∀ i, IsProbabilityMeasure (D i)) (hD' : ∀ i, IsProbabilityMeasure (D' i)) (i : U)
    (w : U → Fin S.T → Bool) :
    ∀ n, dTV (Q.law D i w n) (Q.law D' i w n) ≤ ρ ^ n * dTV (D i) (D' i)
  | 0 => by simp [law]
  | n + 1 => by
      have h1 := Q.law_prob hD i w n
      have h2 := Q.law_prob hD' i w n
      simp only [law]
      calc _ ≤ ρ * dTV (Q.law D i w n) (Q.law D' i w n) := hc _ _ _ _ _ h1 h2
        _ ≤ ρ * (ρ ^ n * dTV (D i) (D' i)) :=
            mul_le_mul_of_nonneg_left (dTV_law_init_le hρ hc hD hD' i w n) hρ
        _ = ρ ^ (n + 1) * dTV (D i) (D' i) := by ring

/-- **Proposition 1, first part, given `W = w`.** Under [rapid mixing with rate
`ρ ≥ 0`](hyp:hρ,hc), [the conditional means from two initial laws differ by at most
`ρ^{t+1}`](goal) at the 0-indexed round `t` (`ρ^t` in the paper's indexing). -/
theorem abs_mean_init_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Q.Contraction ρ) {D D' : U → Measure St}
    (hD : ∀ i, IsProbabilityMeasure (D i)) (hD' : ∀ i, IsProbabilityMeasure (D' i)) (i : U)
    (t : Fin S.T) (w : U → Fin S.T → Bool) :
    |Q.mean D i t w - Q.mean D' i t w| ≤ ρ ^ (t.val + 1) := by
  have := Q.law_prob hD i w (t.val + 1)
  have := Q.law_prob hD' i w (t.val + 1)
  have := hD i
  have := hD' i
  unfold mean
  refine (abs_integral_sub_le_dTV _ _ (Q.μ_meas i t _) (Q.μ_mem i t _)).trans ?_
  refine (Q.dTV_law_init_le hρ hc hD hD' i w (t.val + 1)).trans ?_
  exact mul_le_of_le_one_right (by positivity) (dTV_le_one _ _)

/-- **Proposition 1, first part.** Under [rapid mixing with rate `ρ ≥ 0`](hyp:hρ,hc), [the mean
outcomes `E_D[Y_{it}]` and `E_{D'}[Y_{it}]` under the design differ by at most `ρ^{t+1}`](goal)
at the 0-indexed round `t`. -/
theorem abs_E_mean_init_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Q.Contraction ρ) {D D' : U → Measure St}
    (hD : ∀ i, IsProbabilityMeasure (D i)) (hD' : ∀ i, IsProbabilityMeasure (D' i)) (i : U)
    (t : Fin S.T) :
    |S.design.E (fun A => Q.mean D i t (S.treat A))
        - S.design.E (fun A => Q.mean D' i t (S.treat A))|
      ≤ ρ ^ (t.val + 1) := by
  rw [← FiniteDesign.E_sub]
  refine (FiniteDesign.abs_E_le_E_abs _ _).trans ?_
  refine (FiniteDesign.E_mono _ fun A => Q.abs_mean_init_le hρ hc hD hD' i t (S.treat A)).trans ?_
  rw [FiniteDesign.E_const]

/-! ### Several transitions -/

/-- The [kernel of `k` consecutive transitions of unit `i` from state `m`](goal). -/
noncomputable def trans (i : U) (w : U → Fin S.T → Bool) (m : ℕ) : ℕ → Kernel St St
  | 0 => Kernel.id
  | k + 1 => Q.P i (m + k) (Markov.col w (m + k)) ∘ₖ trans i w m k

instance trans_markov (i : U) (w : U → Fin S.T → Bool) (m : ℕ) :
    ∀ k, IsMarkovKernel (Q.trans i w m k)
  | 0 => by simp only [trans]; infer_instance
  | k + 1 => by have := trans_markov i w m k; simp only [trans]; infer_instance

/-- Under [rapid mixing with rate `ρ ≥ 0`](hyp:hρ,hc), [the laws after `k` transitions from two
states are within `ρᵏ`](goal). -/
lemma dTV_trans_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Q.Contraction ρ) (i : U) (w : U → Fin S.T → Bool)
    (m : ℕ) (x y : St) : ∀ k, dTV (Q.trans i w m k x) (Q.trans i w m k y) ≤ ρ ^ k
  | 0 => by rw [pow_zero]; exact dTV_le_one _ _
  | k + 1 => by
      simp only [trans, Kernel.comp_apply]
      calc _ ≤ ρ * dTV (Q.trans i w m k x) (Q.trans i w m k y) :=
            hc _ _ _ _ _ inferInstance inferInstance
        _ ≤ ρ * ρ ^ k := mul_le_mul_of_nonneg_left (dTV_trans_le hρ hc i w m x y k) hρ
        _ = ρ ^ (k + 1) := by ring

lemma law_eq_trans (D : U → Measure St) (i : U) (w : U → Fin S.T → Bool) :
    ∀ n, Q.law D i w n = Q.trans i w 0 n ∘ₘ D i
  | 0 => by simp [law, trans]
  | n + 1 => by rw [law, law_eq_trans D i w n, trans, Measure.comp_assoc, zero_add]

end StateModel

end JiaKallusYu
