/-
Jia, Kallus & Yu (arXiv:2312.15574v6): a concrete Markov model used by the witnesses and the
counterexamples, the *copy chain*.

Each unit has a binary state. At every round, with probability `ρ` the state is kept, and with
probability `1 − ρ` it is refreshed to the unit's own current treatment. The outcome is
`Y_{it} = S_{it} W_{it}`. So `μ_{it}(s, w) = s · w_i ∈ {0, 1}` (Assumption 2.1, no noise) and the
kernel depends only on the unit's own treatment (Assumption 2.3, `i ∈ nb i`).

* `copyP`, `push_copyP`: `fP = ρ f + (1 − ρ) δ_{w_i}` for a probability vector `f`.
* `copy_contraction`: `d_TV(fP, gP) = ρ d_TV(f, g)`, so rapid mixing (Assumption 2.4) holds with
  exactly `ρ = e^{−1/t_mix}`.
* `copyChain`: the Markov model; `law_zero_true`, `law_succ_true`: the probability of state `1`
  follows `p₀ = ρ D(1) + (1 − ρ) w₀`, `p_{n+1} = ρ pₙ + (1 − ρ) w_{n+1}`; `mean_eq`:
  `E[Y_{it} | W = w] = w_{it} p_t`. `law_zero_true'`, `mean_eq'`: the same from any initial laws.
* `FullModel.lean` puts the chain's random states into the outcome model
  (`CopyChain.full_cc`).
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Markov

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace JiaKallusYu

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

/-- The [copy-chain kernel](goal): keep the state with probability `ρ`, else copy the unit's
treatment. -/
noncomputable def copyP (ρ : ℝ) (i : U) (v : U → Bool) (s s' : Bool) : ℝ :=
  ρ * (if s' = s then 1 else 0) + (1 - ρ) * (if s' = v i then 1 else 0)

omit [Fintype U] [DecidableEq U] in
lemma push_copyP {ρ : ℝ} {f : Bool → ℝ} (hf : IsProb f) (i : U) (v : U → Bool) (s' : Bool) :
    push f (copyP ρ i v) s' = ρ * f s' + (1 - ρ) * (if s' = v i then 1 else 0) := by
  have h2 := hf.2
  simp only [Fintype.sum_bool] at h2
  have hft : f true = 1 - f false := by linarith
  unfold push copyP
  simp only [Fintype.sum_bool]
  cases s' <;> cases v i <;> simp <;> (try rw [hft]) <;> ring

omit [Fintype U] [DecidableEq U] in
/-- [The copy chain contracts total variation by exactly `ρ`](goal), for [`0 ≤ ρ`](hyp:hρ). -/
lemma copy_tv {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : Bool → ℝ} (hf : IsProb f) (hg : IsProb g) (i : U)
    (v : U → Bool) : tv (push f (copyP ρ i v)) (push g (copyP ρ i v)) = ρ * tv f g := by
  unfold tv
  simp only [push_copyP hf, push_copyP hg]
  have : ∀ s : Bool, |ρ * f s + (1 - ρ) * (if s = v i then 1 else 0)
      - (ρ * g s + (1 - ρ) * (if s = v i then 1 else 0))| = ρ * |f s - g s| := by
    intro s
    rw [show ρ * f s + (1 - ρ) * (if s = v i then 1 else 0)
      - (ρ * g s + (1 - ρ) * (if s = v i then 1 else 0)) = ρ * (f s - g s) by ring, abs_mul,
      abs_of_nonneg hρ]
  simp_rw [this, ← Finset.mul_sum]
  ring

/-- The [copy-chain Markov model](goal) with [rate `ρ ∈ [0, 1]`](hyp:hρ0,hρ1) and [initial
laws `D`](hyp:D,hD). -/
noncomputable def copyChain (S : Setup U K) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (D : U → Bool → ℝ) (hD : ∀ i, IsProb (D i)) : Markov S Bool where
  init := D
  init_isProb := hD
  P := fun i _ v => copyP ρ i v
  P_nonneg := fun i n v s s' => by
    unfold copyP
    have : 0 ≤ 1 - ρ := by linarith
    split_ifs <;> linarith
  P_sum := fun i n v s => by
    unfold copyP
    simp only [Fintype.sum_bool]
    cases s <;> cases v i <;> simp <;> ring
  P_local := fun i n v v' h => by
    funext s s'
    unfold copyP
    rw [h i (S.self_mem i)]
  μ := fun i _ s v => if s && v i then 1 else 0
  μ_mem := fun i t s v => by constructor <;> split_ifs <;> norm_num
  μ_local := fun i t s v v' h => by
    rw [h i (S.self_mem i)]

namespace CopyChain

variable (S : Setup U K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (D : U → Bool → ℝ)
  (hD : ∀ i, IsProb (D i))

omit [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U] in
theorem contraction : (copyChain S ρ hρ0 hρ1 D hD).Contraction ρ := by
  intro i n v f g hf hg
  exact (copy_tv hρ0 hf hg i v).le

omit [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U] in
lemma law_zero_true (i : U) (w : U → Fin S.T → Bool) :
    (copyChain S ρ hρ0 hρ1 D hD).law D i w 0 true
      = ρ * D i true + (1 - ρ) * (if Markov.col w 0 i then 1 else 0) := by
  simp only [Markov.law]
  show push (D i) (copyP ρ i (Markov.col w 0)) true = _
  rw [push_copyP (hD i)]
  cases Markov.col w 0 i <;> simp

lemma law_succ_true (i : U) (w : U → Fin S.T → Bool) (n : ℕ) :
    (copyChain S ρ hρ0 hρ1 D hD).law D i w (n + 1) true
      = ρ * (copyChain S ρ hρ0 hρ1 D hD).law D i w n true
        + (1 - ρ) * (if Markov.col w (n + 1) i then 1 else 0) := by
  simp only [Markov.law]
  show push ((copyChain S ρ hρ0 hρ1 D hD).law D i w n) (copyP ρ i (Markov.col w (n + 1))) true = _
  rw [push_copyP ((copyChain S ρ hρ0 hρ1 D hD).law_isProb hD i w n)]
  cases Markov.col w (n + 1) i <;> simp

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma mean_eq (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    (copyChain S ρ hρ0 hρ1 D hD).mean D i t w
      = (if w i t then 1 else 0) * (copyChain S ρ hρ0 hρ1 D hD).law D i w t.val true := by
  unfold Markov.mean
  have hc : Markov.col w t.val i = w i t := by
    unfold Markov.col; rw [dif_pos t.isLt]
  simp only [Fintype.sum_bool]
  show (copyChain S ρ hρ0 hρ1 D hD).law D i w t.val true
      * (if (true && Markov.col w t.val i) then 1 else 0)
    + (copyChain S ρ hρ0 hρ1 D hD).law D i w t.val false
      * (if (false && Markov.col w t.val i) then 1 else 0) = _
  rw [hc]
  cases w i t <;> simp

/-! The same facts for the law started from [any initial laws `D'`](hyp:D',hD') (used by models
with a joint initial law, `Markov.latentModel`). -/

omit [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U] in
lemma law_zero_true' (D' : U → Bool → ℝ) (hD' : ∀ i, IsProb (D' i)) (i : U)
    (w : U → Fin S.T → Bool) :
    (copyChain S ρ hρ0 hρ1 D hD).law D' i w 0 true
      = ρ * D' i true + (1 - ρ) * (if Markov.col w 0 i then 1 else 0) := by
  simp only [Markov.law]
  show push (D' i) (copyP ρ i (Markov.col w 0)) true = _
  rw [push_copyP (hD' i)]
  cases Markov.col w 0 i <;> simp

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma mean_eq' (D' : U → Bool → ℝ) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    (copyChain S ρ hρ0 hρ1 D hD).mean D' i t w
      = (if w i t then 1 else 0) * (copyChain S ρ hρ0 hρ1 D hD).law D' i w t.val true := by
  unfold Markov.mean
  have hc : Markov.col w t.val i = w i t := by
    unfold Markov.col; rw [dif_pos t.isLt]
  simp only [Fintype.sum_bool]
  show (copyChain S ρ hρ0 hρ1 D hD).law D' i w t.val true
      * (if (true && Markov.col w t.val i) then 1 else 0)
    + (copyChain S ρ hρ0 hρ1 D hD).law D' i w t.val false
      * (if (false && Markov.col w t.val i) then 1 else 0) = _
  rw [hc]
  cases w i t <;> simp

end CopyChain

end JiaKallusYu
