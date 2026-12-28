/-
Jia, Kallus & Yu (arXiv:2312.15574v6), §2.1–2.4: the outcome model and the radius-`r` truncated
Horvitz–Thompson estimator, on a finite probability space.

The paper's randomness is the design `W` together with the unobserved states `S` and the noise
`ε`. Here a `Model` gives, for every treatment matrix `w`, a finite law `κ w` of an environment
`ω` (states and noise) and the outcomes `Y i t w ω`. The joint law of `(A, ω)` is `joint`: draw
the cell assignment `A` from the clustered switchback design, then `ω ~ κ (treat A)`
(`mixDesign`). Every moment in the paper is a moment of `joint`.

* `m i t w = E[Y_{it} | W = w]`, `cc = Cov(Y_{it}, Y_{i't'} | W = w)`.
* `gHT r i t A = X_{it1}/p_{it1} − X_{it0}/p_{it0}`, `hY` (the paper's `Ŷ^r_{ita}`), `hD`
  (`Δ̂^r_{it} = gHT · Y_{it}`), `est` (`Δ̂^r`), `gate` (`Δ`, Definition 2).
* Hypotheses on the model, each a consequence of the paper's assumptions (the map is in
  `docs/notes/jia-kallus-yu-proof-check.md`):
  - `MeanBounded`: `0 ≤ m ≤ 1` (Assumption 1, `μ ∈ [0, 1]`, with `E[ε | S, W] = 0`);
  - `Causal`: `m i t` depends only on the treatments of `nb i` up to round `t` (eq. 2.1);
  - `Mixing ρ`: if `w, w'` agree on `nb i × [t − n, t]` then `|m i t w − m i t w'| ≤ ρⁿ`
    (Lemma 2 with `μ ∈ [0, 1]`, `ρ = e^{−1/t_mix}`; derived from a finite Markov model in
    `Markov.lean`);
  - `SecondMoment M₂`: `E[Y_{it}² | W] ≤ M₂` (`M₂ = 1 + σ²`: `μ² ≤ 1`, `E[ε² | S, W] ≤ σ²`);
  - `CondCov ρ`: for distinct `(i, t) ≠ (i', t')`, `|Cov(Y_{it}, Y_{i't'} | W)| ≤ ρ^{|t − t'|}`
    if `i = i'` and `= 0` if `i ≠ i'`. `FullModel.lean` derives it for finite Markov
    models (`Markov.full_condCov`) and `General.lean` for the paper's model
    (`Realization.condCov`). The second half uses the paper's independence across units given
    `W`; a shared initial state breaks it (`ExShared` in `Counterexamples.lean`).
* Design facts: `E_X_div` (`E[X/p] = 1`), `abs_gHT`, `E_abs_gHT` (`E|gHT| = 2`), `E_gHT_sq`
  (`E[gHT²] = 1/p₁ + 1/p₀`), `E_joint` (expectations average the conditional ones).
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Setting
public import ExperimentLib.Core.Design.MixtureDesign
public import Causalean.Experimentation.DesignBased.EdgeVarianceBound

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib

set_option linter.unusedSectionVars false

namespace JiaKallusYu

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

namespace Setup

variable (S : Setup U K)

/-- The [Horvitz–Thompson weight](goal) `X_{it1}/p_{it1} − X_{it0}/p_{it0}` of a cell
assignment. -/
noncomputable def gHT (r : ℕ) (i : U) (t : Fin S.T) (A : K × Fin S.T → Bool) : ℝ :=
  S.X r true i t (S.treat A) / S.expProb r true i t
    - S.X r false i t (S.treat A) / S.expProb r false i t

/-- [`E[X^r_{ita} / p^r_{ita}] = 1`](goal). -/
lemma E_X_div (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) :
    S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const]
  exact mul_inv_cancel₀ (S.expProb_pos r a i t).ne'

/-- [`E[(X^r_{ita} / p^r_{ita}) c] = c`](goal). -/
lemma E_X_div_mul_const (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) (c : ℝ) :
    S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t * c) = c := by
  rw [FiniteDesign.E_mul_const, E_X_div, one_mul]

lemma abs_gHT (r : ℕ) (i : U) (t : Fin S.T) (A : K × Fin S.T → Bool) :
    |S.gHT r i t A| = S.X r true i t (S.treat A) / S.expProb r true i t
      + S.X r false i t (S.treat A) / S.expProb r false i t := by
  have h := S.X_true_mul_X_false r i t (S.treat A)
  have p1 := S.expProb_pos r true i t
  have p0 := S.expProb_pos r false i t
  unfold gHT X at *
  split_ifs at * <;> simp_all [abs_of_pos, div_pos]

lemma abs_gHT_eq (r : ℕ) (i : U) (t : Fin S.T) :
    (fun A => |S.gHT r i t A|) = fun A => S.X r true i t (S.treat A) / S.expProb r true i t
      + S.X r false i t (S.treat A) / S.expProb r false i t :=
  funext (S.abs_gHT r i t)

/-- [`E|gHT| = 2`](goal). -/
theorem E_abs_gHT (r : ℕ) (i : U) (t : Fin S.T) :
    S.design.E (fun A => |S.gHT r i t A|) = 2 := by
  rw [abs_gHT_eq, FiniteDesign.E_add, E_X_div, E_X_div]; norm_num

lemma gHT_sq (r : ℕ) (i : U) (t : Fin S.T) (A : K × Fin S.T → Bool) :
    S.gHT r i t A ^ 2 = S.X r true i t (S.treat A) / S.expProb r true i t ^ 2
      + S.X r false i t (S.treat A) / S.expProb r false i t ^ 2 := by
  have h := S.X_true_mul_X_false r i t (S.treat A)
  unfold gHT X at *
  split_ifs at * <;> simp_all <;> ring

/-- [`E[gHT²] = 1/p₁ + 1/p₀`](goal). -/
theorem E_gHT_sq (r : ℕ) (i : U) (t : Fin S.T) :
    S.design.E (fun A => S.gHT r i t A ^ 2)
      = 1 / S.expProb r true i t + 1 / S.expProb r false i t := by
  rw [FiniteDesign.E_congr _ (S.gHT_sq r i t), FiniteDesign.E_add]
  have h : ∀ a : Bool, S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t ^ 2)
      = 1 / S.expProb r a i t := by
    intro a
    have hp := (S.expProb_pos r a i t).ne'
    have : (fun A => S.X r a i t (S.treat A) / S.expProb r a i t ^ 2)
        = fun A => S.X r a i t (S.treat A) / S.expProb r a i t * (1 / S.expProb r a i t) := by
      funext A; field_simp
    rw [this, E_X_div_mul_const]
  rw [h, h]

/-- The [weight `gHT` reads only `cells(i, t)`](goal). -/
lemma readsOnly_gHT (r : ℕ) (i : U) (t : Fin S.T) :
    Statistics.DesignBased.ReadsOnly (α := fun _ : K × Fin S.T => Bool) (S.cells r i t)
      (S.gHT r i t) := by
  intro A A' h
  have h1 : S.X r true i t (S.treat A) = S.X r true i t (S.treat A') :=
    S.readsOnly_X r true i t A A' h
  have h0 : S.X r false i t (S.treat A) = S.X r false i t (S.treat A') :=
    S.readsOnly_X r false i t A A' h
  unfold gHT
  rw [h1, h0]

end Setup

/-- An [outcome model](goal) over [a setting](hyp:S): [for each treatment matrix, a finite law
of the environment (states and noise)](hyp:κ) and [the outcomes](hyp:Y). -/
structure Model (S : Setup U K) (Ω : Type*) [Fintype Ω] where
  /-- The law of the environment given the treatment matrix. -/
  κ : (U → Fin S.T → Bool) → FiniteDesign Ω
  /-- The outcome of each unit-round given the treatment matrix and the environment. -/
  Y : U → Fin S.T → (U → Fin S.T → Bool) → Ω → ℝ

namespace Model

variable {S : Setup U K} {Ω : Type*} [Fintype Ω] (M : Model S Ω)

/-- The [conditional mean outcome `E[Y_{it} | W = w]`](goal). -/
noncomputable def m (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) : ℝ := (M.κ w).E (M.Y i t w)

/-- The [conditional covariance `Cov(Y_{it}, Y_{i't'} | W = w)`](goal). -/
noncomputable def cc (i : U) (t : Fin S.T) (i' : U) (t' : Fin S.T) (w : U → Fin S.T → Bool) : ℝ :=
  (M.κ w).Cov (M.Y i t w) (M.Y i' t' w)

/-- The [joint law of the cell assignment and the environment](goal). -/
noncomputable def joint : FiniteDesign ((K × Fin S.T → Bool) × Ω) :=
  mixDesign S.design (fun A => M.κ (S.treat A))

/-- The [paper's `Ŷ^r_{ita} = X^r_{ita} Y_{it} / p^r_{ita}`](goal). -/
noncomputable def hY (r : ℕ) (a : Bool) (i : U) (t : Fin S.T)
    (z : (K × Fin S.T → Bool) × Ω) : ℝ :=
  S.X r a i t (S.treat z.1) / S.expProb r a i t * M.Y i t (S.treat z.1) z.2

/-- The [HT term `Δ̂^r_{it} = Ŷ^r_{it1} − Ŷ^r_{it0}`](goal). -/
noncomputable def hD (r : ℕ) (i : U) (t : Fin S.T) (z : (K × Fin S.T → Bool) × Ω) : ℝ :=
  S.gHT r i t z.1 * M.Y i t (S.treat z.1) z.2

lemma hD_eq (r : ℕ) (i : U) (t : Fin S.T) (z : (K × Fin S.T → Bool) × Ω) :
    M.hD r i t z = M.hY r true i t z - M.hY r false i t z := by
  unfold hD hY Setup.gHT; ring

/-- The [radius-`r` truncated Horvitz–Thompson estimator `Δ̂^r`](goal) (Definition 5). -/
noncomputable def est (r : ℕ) (z : (K × Fin S.T → Bool) × Ω) : ℝ :=
  (1 / ((Fintype.card U : ℝ) * S.T)) * ∑ i, ∑ t, M.hD r i t z

/-- The [global average treatment effect `Δ`](goal) (Definition 2). -/
noncomputable def gate : ℝ :=
  (1 / ((Fintype.card U : ℝ) * S.T)) *
    ∑ i, ∑ t, (M.m i t (fun _ _ => true) - M.m i t (fun _ _ => false))

/-- The [gap `|t − t'|`](goal) between two rounds. -/
def gap (t t' : Fin S.T) : ℕ := (t.val - t'.val) + (t'.val - t.val)

/-- [Conditional means lie in `[0, 1]`](goal). -/
def MeanBounded : Prop := ∀ i t w, 0 ≤ M.m i t w ∧ M.m i t w ≤ 1

/-- [`m i t` depends only on the treatments of `nb i` up to round `t`](goal). -/
def Causal : Prop :=
  ∀ i t w w', (∀ j ∈ S.nb i, ∀ s : Fin S.T, s.val ≤ t.val → w j s = w' j s) →
    M.m i t w = M.m i t w'

/-- **Decaying temporal interference** (the conclusion of Lemma 2 for the mean): [agreement
on `nb i × [t − n, t]` moves `m i t` by at most `ρⁿ`](goal). -/
def Mixing (ρ : ℝ) : Prop :=
  ∀ i t (n : ℕ) w w', (∀ j ∈ S.nb i, ∀ s : Fin S.T, t.val - n ≤ s.val → s.val ≤ t.val →
    w j s = w' j s) → |M.m i t w - M.m i t w'| ≤ ρ ^ n

/-- [Conditional second moments are at most `M₂`](goal). -/
def SecondMoment (M2 : ℝ) : Prop := ∀ i t w, (M.κ w).E (fun e => M.Y i t w e ^ 2) ≤ M2

/-- [Conditional covariances decay in time within a unit and vanish across units](goal). -/
def CondCov (ρ : ℝ) : Prop :=
  ∀ i t i' t' w, (i, t) ≠ (i', t') →
    |M.cc i t i' t' w| ≤ if i = i' then ρ ^ gap t t' else 0

omit [Fintype U] [DecidableEq U] in
/-- [Joint expectations average the conditional ones](goal). -/
lemma E_joint (F : (K × Fin S.T → Bool) × Ω → ℝ) :
    M.joint.E F = S.design.E (fun A => (M.κ (S.treat A)).E (fun e => F (A, e))) :=
  E_mixDesign _ _ F

/-- [`E[Ŷ^r_{ita}] = E[X^r_{ita} m_{it}(W)/p^r_{ita}]`](goal). -/
lemma E_hY (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) :
    M.joint.E (M.hY r a i t)
      = S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t
      * M.m i t (S.treat A)) := by
  rw [E_joint]
  refine FiniteDesign.E_congr _ fun A => ?_
  unfold hY m
  exact FiniteDesign.E_const_mul (M.κ (S.treat A))
    (S.X r a i t (S.treat A) / S.expProb r a i t) (M.Y i t (S.treat A))

/-- [`E[Δ̂_{it} | A] = gHT · m_{it}`](goal). -/
lemma condE_hD (r : ℕ) (i : U) (t : Fin S.T) (A : K × Fin S.T → Bool) :
    (M.κ (S.treat A)).E (fun e => M.hD r i t (A, e)) = S.gHT r i t A * M.m i t (S.treat A) := by
  unfold hD m
  exact FiniteDesign.E_const_mul (M.κ (S.treat A)) (S.gHT r i t A) (M.Y i t (S.treat A))

end Model

end JiaKallusYu
