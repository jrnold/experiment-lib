/-
Jia, Kallus & Yu (arXiv:2312.15574v6), §2.1 and Lemma 6.1: rapid mixing for finite-state
Markov models, and what it gives the conditional means.

A `Markov S St` model has a finite state space `St`, initial laws `init i` (the law of the state
before round 0), kernels `P i n v` for the transition into round `n` that depend on the column `v`
of treatments only through `nb i` (Assumption 2.3), and outcome functions `μ i t s v ∈ [0, 1]`
that depend on `v` only through `nb i` (Assumption 2.1). Given `W = w`, unit `i`'s state law at
round `n` is `law init i w n`, and `mean i t w = Σ_s law(s) μ(s, w_{·t})` is `E[Y_{it} | W = w]`
(the noise has conditional mean zero). Only the marginal law of each unit enters `mean`, so the
initial laws are per unit.

* `tv`: total variation `½ Σ |f − g|`. `Contraction ρ` is Assumption 2.4 (rapid mixing) with
  `ρ = e^{−1/t_mix}`: `d_TV(fP, gP) ≤ ρ d_TV(f, g)` for every kernel and all laws `f, g`.
* `law_isProb`, `law_congr`: laws are probability vectors and depend only on the treatments of
  `nb i` up to round `n` (eq. 2.1).
* `tv_law_le` (Lemma 6.1): if `w, w'` agree on `nb i × [n − m, n]` then
  `d_TV(law_n(w), law_n(w')) ≤ ρ^m`. `abs_mean_sub_le`: `|mean w − mean w'| ≤ ρ^m`.
* `tv_law_init_le` (Proposition 2.2, first part): two initial laws give state laws at round `n`
  within `ρ^{n+1} d_TV(init, init')`.
* `Model.ofMean`: the deterministic model with outcomes equal to given conditional means
  (environment `Unit`). `markov_mixing`, `markov_meanBounded`, `markov_causal`: the model built
  from a Markov model's means satisfies `Mixing ρ`, `MeanBounded` and `Causal`, which is all that
  the bias bound (`bias_le`) uses. `FullModel.lean` builds the model with random states and
  noise and derives `CondCov` and `SecondMoment` as well.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Model

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign)

set_option linter.unusedSectionVars false

namespace JiaKallusYu

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

/-! ### Laws, kernels and total variation -/

section TV

variable {St : Type*} [Fintype St]

/-- [`f` is a probability vector](goal). -/
def IsProb (f : St → ℝ) : Prop := (∀ s, 0 ≤ f s) ∧ ∑ s, f s = 1

/-- The [law after one transition](goal) `fP`. -/
def push (f : St → ℝ) (P : St → St → ℝ) : St → ℝ := fun s' => ∑ s, f s * P s s'

/-- The [total variation distance](goal) `½ Σ |f − g|`. -/
noncomputable def tv (f g : St → ℝ) : ℝ := (1 / 2) * ∑ s, |f s - g s|

lemma tv_nonneg (f g : St → ℝ) : 0 ≤ tv f g := by
  unfold tv; positivity

lemma tv_self (f : St → ℝ) : tv f f = 0 := by simp [tv]

lemma tv_le_one {f g : St → ℝ} (hf : IsProb f) (hg : IsProb g) : tv f g ≤ 1 := by
  unfold tv
  have : ∑ s, |f s - g s| ≤ ∑ s, (f s + g s) :=
    Finset.sum_le_sum fun s _ => by
      rw [abs_le]; constructor <;> linarith [hf.1 s, hg.1 s]
  rw [Finset.sum_add_distrib, hf.2, hg.2] at this
  linarith

lemma push_isProb {f : St → ℝ} (hf : IsProb f) {P : St → St → ℝ} (hP0 : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1) : IsProb (push f P) := by
  refine ⟨fun s' => Finset.sum_nonneg fun s _ => mul_nonneg (hf.1 s) (hP0 s s'), ?_⟩
  unfold push
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP1, mul_one]
  exact hf.2

/-- **Means move by at most the total variation.** For [probability vectors `f`, `g`](hyp:hf,hg)
and [a function with values in `[0, 1]`](hyp:hμ), [`|Σ f μ − Σ g μ| ≤ d_TV(f, g)`](goal). -/
lemma abs_sum_sub_le_tv {f g : St → ℝ} (hf : IsProb f) (hg : IsProb g) {μ : St → ℝ}
    (hμ : ∀ s, 0 ≤ μ s ∧ μ s ≤ 1) :
    |∑ s, f s * μ s - ∑ s, g s * μ s| ≤ tv f g := by
  have h : ∑ s, f s * μ s - ∑ s, g s * μ s = ∑ s, (f s - g s) * (μ s - 1 / 2) := by
    have e1 : ∑ s, (f s - g s) * (μ s - 1 / 2)
        = ∑ s, (f s * μ s - g s * μ s) - (1 / 2) * ∑ s, (f s - g s) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hf.2, hg.2] at e1
    linarith
  rw [h]
  unfold tv
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul]
  have : |μ s - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hμ s]
  nlinarith [abs_nonneg (f s - g s)]

end TV

/-! ### Markov models -/

/-- A [finite-state Markov model](goal) over [a setting](hyp:S): [initial laws](hyp:init),
[local kernels](hyp:P) and [local outcome functions in `[0, 1]`](hyp:μ). -/
structure Markov (S : Setup U K) (St : Type*) [Fintype St] where
  /-- The initial law of the state of each unit. -/
  init : U → St → ℝ
  init_isProb : ∀ i, IsProb (init i)
  /-- The transition kernel of each unit at step `n`, given the treatment vector `v`. -/
  P : U → ℕ → (U → Bool) → St → St → ℝ
  P_nonneg : ∀ i n v s s', 0 ≤ P i n v s s'
  P_sum : ∀ i n v s, ∑ s', P i n v s s' = 1
  P_local : ∀ i n v v', (∀ j ∈ S.nb i, v j = v' j) → P i n v = P i n v'
  /-- The mean outcome of each unit-round given its state and the treatment vector. -/
  μ : U → Fin S.T → St → (U → Bool) → ℝ
  μ_mem : ∀ i t s v, 0 ≤ μ i t s v ∧ μ i t s v ≤ 1
  μ_local : ∀ i t s v v', (∀ j ∈ S.nb i, v j = v' j) → μ i t s v = μ i t s v'

namespace Markov

variable {S : Setup U K} {St : Type*} [Fintype St] (Mk : Markov S St)

/-- The [treatment column at round `n`](goal) (all control past the horizon). -/
def col (w : U → Fin S.T → Bool) (n : ℕ) : U → Bool :=
  fun j => if h : n < S.T then w j ⟨n, h⟩ else false

/-- The [state law of unit `i` at round `n`](goal) given [`W = w`](hyp:w), from [initial
laws](hyp:D). -/
noncomputable def law (D : U → St → ℝ) (i : U) (w : U → Fin S.T → Bool) : ℕ → St → ℝ
  | 0 => push (D i) (Mk.P i 0 (col w 0))
  | n + 1 => push (law D i w n) (Mk.P i (n + 1) (col w (n + 1)))

/-- The [conditional mean outcome](goal) `E[Y_{it} | W = w]`. -/
noncomputable def mean (D : U → St → ℝ) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) : ℝ :=
  ∑ s, Mk.law D i w t.val s * Mk.μ i t s (col w t.val)

/-- **Rapid mixing** (Assumption 2.4) with [rate `ρ`](hyp:ρ). -/
def Contraction (ρ : ℝ) : Prop :=
  ∀ i n v (f g : St → ℝ), IsProb f → IsProb g → tv (push f (Mk.P i n v)) (push g (Mk.P i n v))
    ≤ ρ * tv f g

lemma law_isProb {D : U → St → ℝ} (hD : ∀ i, IsProb (D i)) (i : U) (w : U → Fin S.T → Bool) :
    ∀ n, IsProb (Mk.law D i w n)
  | 0 => push_isProb (hD i) (Mk.P_nonneg i 0 _) (Mk.P_sum i 0 _)
  | n + 1 => push_isProb (law_isProb hD i w n) (Mk.P_nonneg i (n + 1) _) (Mk.P_sum i (n + 1) _)

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma col_agree {i : U} {w w' : U → Fin S.T → Bool} {n : ℕ}
    (h : ∀ j ∈ S.nb i, ∀ s : Fin S.T, s.val = n → w j s = w' j s) :
    ∀ j ∈ S.nb i, col w n j = col w' n j := by
  intro j hj
  unfold col
  split_ifs with hn
  · exact h j hj ⟨n, hn⟩ rfl
  · rfl

/-- **Causality.** [The law at round `n` depends only on the treatments of `nb i` up to round
`n`](goal). -/
lemma law_congr (D : U → St → ℝ) (i : U) {w w' : U → Fin S.T → Bool} :
    ∀ n, (∀ j ∈ S.nb i, ∀ s : Fin S.T, s.val ≤ n → w j s = w' j s) →
      Mk.law D i w n = Mk.law D i w' n
  | 0, h => by
      simp only [law]
      rw [Mk.P_local i 0 _ _ (col_agree fun j hj s hs => h j hj s hs.le)]
  | n + 1, h => by
      simp only [law]
      rw [law_congr D i n (fun j hj s hs => h j hj s (by omega)),
        Mk.P_local i (n + 1) _ _ (col_agree fun j hj s hs => h j hj s hs.le)]

/-- **Lemma 6.1 (decaying temporal interference), for state laws.** Under [rapid mixing with rate
`ρ ≥ 0`](hyp:hρ,hc), if [`w`, `w'` agree on `nb i × [n − m, n]`](hyp:h) then [`d_TV(law_n(w),
law_n(w')) ≤ ρ^m`](goal). -/
theorem tv_law_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Mk.Contraction ρ) {D : U → St → ℝ}
    (hD : ∀ i, IsProb (D i)) (i : U) (w w' : U → Fin S.T → Bool) :
    ∀ m n, (∀ j ∈ S.nb i, ∀ s : Fin S.T, n - m ≤ s.val → s.val ≤ n → w j s = w' j s) →
      tv (Mk.law D i w n) (Mk.law D i w' n) ≤ ρ ^ m
  | 0, n, _ => by
      rw [pow_zero]; exact tv_le_one (Mk.law_isProb hD i w n) (Mk.law_isProb hD i w' n)
  | m + 1, 0, h => by
      rw [Mk.law_congr D i 0 (fun j hj s hs => h j hj s (by omega) hs), tv_self]
      positivity
  | m + 1, n + 1, h => by
      simp only [law]
      rw [Mk.P_local i (n + 1) _ _ (col_agree fun j hj s hs => h j hj s (by omega) hs.le)]
      calc _ ≤ ρ * tv (Mk.law D i w n) (Mk.law D i w' n) :=
            hc _ _ _ _ _ (Mk.law_isProb hD i w n) (Mk.law_isProb hD i w' n)
        _ ≤ ρ * ρ ^ m := mul_le_mul_of_nonneg_left
            (tv_law_le hρ hc hD i w w' m n fun j hj s hs1 hs2 => h j hj s (by omega) (by omega)) hρ
        _ = ρ ^ (m + 1) := by ring

/-- **Lemma 6.1, for means.** Under [rapid mixing with rate `ρ ≥ 0`](hyp:hρ,hc), if [`w`, `w'`
agree on `nb i × [t − m, t]`](hyp:h) then [`|E[Y_{it} | w] − E[Y_{it} | w']| ≤ ρ^m`](goal). -/
theorem abs_mean_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Mk.Contraction ρ) {D : U → St → ℝ}
    (hD : ∀ i, IsProb (D i)) (i : U) (t : Fin S.T) (m : ℕ) (w w' : U → Fin S.T → Bool)
    (h : ∀ j ∈ S.nb i, ∀ s : Fin S.T, t.val - m ≤ s.val → s.val ≤ t.val → w j s = w' j s) :
    |Mk.mean D i t w - Mk.mean D i t w'| ≤ ρ ^ m := by
  unfold mean
  have hμ : ∀ s, Mk.μ i t s (col w t.val) = Mk.μ i t s (col w' t.val) := fun s =>
    Mk.μ_local i t s _ _ (col_agree fun j hj s' hs' => h j hj s' (by omega) hs'.le)
  simp_rw [hμ]
  exact (abs_sum_sub_le_tv (Mk.law_isProb hD i w _) (Mk.law_isProb hD i w' _)
    (fun s => Mk.μ_mem i t s _)).trans (Mk.tv_law_le hρ hc hD i w w' m t.val h)

/-- **Proposition 2.2 (initial state), first part.** Under [rapid mixing with rate
`ρ ≥ 0`](hyp:hρ,hc), [state laws from two initial laws are within `ρ^{n+1} d_TV(D_i, D'_i)` at
round `n`](goal). -/
theorem tv_law_init_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Mk.Contraction ρ) {D D' : U → St → ℝ}
    (hD : ∀ i, IsProb (D i)) (hD' : ∀ i, IsProb (D' i)) (i : U) (w : U → Fin S.T → Bool) :
    ∀ n, tv (Mk.law D i w n) (Mk.law D' i w n) ≤ ρ ^ (n + 1) * tv (D i) (D' i)
  | 0 => by
      simp only [law, zero_add, pow_one]
      exact hc _ _ _ _ _ (hD i) (hD' i)
  | n + 1 => by
      simp only [law]
      calc _ ≤ ρ * tv (Mk.law D i w n) (Mk.law D' i w n) :=
            hc _ _ _ _ _ (Mk.law_isProb hD i w n) (Mk.law_isProb hD' i w n)
        _ ≤ ρ * (ρ ^ (n + 1) * tv (D i) (D' i)) :=
            mul_le_mul_of_nonneg_left (tv_law_init_le hρ hc hD hD' i w n) hρ
        _ = ρ ^ (n + 1 + 1) * tv (D i) (D' i) := by ring

/-- [Means from two initial laws differ by at most `ρ^{t+1}`](goal). -/
theorem abs_mean_init_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Mk.Contraction ρ) {D D' : U → St → ℝ}
    (hD : ∀ i, IsProb (D i)) (hD' : ∀ i, IsProb (D' i)) (i : U) (t : Fin S.T)
    (w : U → Fin S.T → Bool) :
    |Mk.mean D i t w - Mk.mean D' i t w| ≤ ρ ^ (t.val + 1) := by
  unfold mean
  refine (abs_sum_sub_le_tv (Mk.law_isProb hD i w _) (Mk.law_isProb hD' i w _)
    (fun s => Mk.μ_mem i t s _)).trans ?_
  refine (Mk.tv_law_init_le hρ hc hD hD' i w t.val).trans ?_
  calc ρ ^ (t.val + 1) * tv (D i) (D' i) ≤ ρ ^ (t.val + 1) * 1 :=
        mul_le_mul_of_nonneg_left (tv_le_one (hD i) (hD' i)) (by positivity)
    _ = _ := mul_one _

end Markov

/-! ### Deterministic models with given means -/

namespace Model

/-- The [model whose outcomes equal the given conditional means](goal) (environment `Unit`). -/
noncomputable def ofMean (S : Setup U K) (μbar : U → Fin S.T → (U → Fin S.T → Bool) → ℝ) :
    Model S Unit where
  κ := fun _ => uniformDesign Unit
  Y := fun i t w _ => μbar i t w

variable {S : Setup U K} (μbar : U → Fin S.T → (U → Fin S.T → Bool) → ℝ)

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
@[simp] lemma ofMean_m (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    (ofMean S μbar).m i t w = μbar i t w := by
  simp [m, ofMean, E_uniformDesign]

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma ofMean_cc (i : U) (t : Fin S.T) (i' : U) (t' : Fin S.T) (w : U → Fin S.T → Bool) :
    (ofMean S μbar).cc i t i' t' w = 0 := by
  simp [cc, ofMean, FiniteDesign.Cov_eq, E_uniformDesign]

omit [Fintype U] [Fintype K] [DecidableEq K] in
lemma ofMean_condCov {ρ : ℝ} (hρ : 0 ≤ ρ) : (ofMean S μbar).CondCov ρ := by
  intro i t i' t' w _
  rw [ofMean_cc, abs_zero]
  split_ifs <;> first | exact le_rfl | positivity

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma ofMean_secondMoment {M2 : ℝ} (h : ∀ i t w, μbar i t w ^ 2 ≤ M2) :
    (ofMean S μbar).SecondMoment M2 := by
  intro i t w
  simpa [ofMean, E_uniformDesign] using h i t w

end Model

namespace Markov

variable {S : Setup U K} {St : Type*} [Fintype St] (Mk : Markov S St)

/-- The [model of a Markov model's conditional means](goal). -/
noncomputable def meanModel : Model S Unit := Model.ofMean S (Mk.mean Mk.init)

theorem markov_meanBounded : Mk.meanModel.MeanBounded := by
  intro i t w
  simp only [meanModel, Model.ofMean_m, mean]
  have hp := Mk.law_isProb Mk.init_isProb i w t.val
  constructor
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (hp.1 s) (Mk.μ_mem i t s _).1
  · calc ∑ s, Mk.law Mk.init i w t.val s * Mk.μ i t s (col w t.val)
        ≤ ∑ s, Mk.law Mk.init i w t.val s * 1 :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Mk.μ_mem i t s _).2 (hp.1 s)
      _ = 1 := by simp_rw [mul_one]; exact hp.2

theorem markov_causal : Mk.meanModel.Causal := by
  intro i t w w' h
  simp only [meanModel, Model.ofMean_m, mean]
  rw [Mk.law_congr Mk.init i t.val h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Mk.μ_local i t s _ _ (col_agree fun j hj s' hs' => h j hj s' hs'.le)]

/-- **Lemma 6.1 ⟹ `Mixing ρ`.** [The means of a Markov model with rapid mixing at rate
`ρ ≥ 0`](hyp:hρ,hc) [satisfy the `Mixing ρ` hypothesis](goal). -/
theorem markov_mixing {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Mk.Contraction ρ) : Mk.meanModel.Mixing ρ := by
  intro i t n w w' h
  simp only [meanModel, Model.ofMean_m]
  exact Mk.abs_mean_sub_le hρ hc Mk.init_isProb i t n w w' h

end Markov

end JiaKallusYu
