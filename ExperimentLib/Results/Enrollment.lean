/-
Partial enrollment: exact bias of the Horvitz–Thompson estimator when only some clusters, and
only some units inside them, are in the experiment (`docs/notes/extensions-results.md` §1;
`clustersel.enrollment`).

**Design** (`enrollDesign`). Each cluster is independently in the treatment arm with probability
`q_T`, in control with probability `q_C`, and otherwise out (`Arm`, `armDesign`). Independently,
unit `j` is enrolled with probability `e_j` (`bernoulliDesign e`). Only enrolled units of treated
clusters are treated (`treated`). `T_i` and `C_i` (`tInd`, `cInd`) flag the enrolled units of
treated and of control clusters. The analysis population is `P = {i : e_i > 0}` (`pop`).

**Estimator and estimand.** `partialHT` is `(1/|P|) ∑_{i∈P} (T_i/(q_T e_i) − C_i/(q_C e_i)) Y_i`
(`partial_ht`). `gateP` is the GATE of treating everyone versus no one, averaged over `P`.

**Model.** `linearOutcomeW a α τ φ₁ φ₀` (from `HajekExposure`):
`Y_i = α_i + τ_i D_i + φ₁ D_i S_i + φ₀ (1 − D_i) S_i`, `S_i = ∑_j a_ij D_j`, for any weights `a`
with no self-loops (`a_ii = 0`; `clustersel.metrics.as_adjacency` removes them). The Python's
model is `a_ij = w_ij / deg_i` (`wShare`), and the library's `linearOutcome G` is `a = G.shareW`.

**Results.**
* `E_partialHT`: `E τ̂ = mean_P (τ_i + φ₁ E[S_i | T] − φ₀ E[S_i | C])` with
  `E[S_i | T] = ∑_j a_ij e_j (1 if j shares i's cluster, else q_T)` (`expoT`) and
  `E[S_i | C] = ∑_j a_ij e_j (0 if j shares i's cluster, else q_T)` (`expoC`).
* `bias_partialHT`: the bias is `−(φ₁ mean_P g_T + φ₀ mean_P g_C)`, with
  `g_T,i = ∑_j a_ij − E[S_i | T]` (`gapT`) and `g_C,i = E[S_i | C]` (`gapC`), as in
  `exposure_gaps` and `partial_bias`.
* `bias_partialHT_weighted`: the note's formula verbatim for `a_ij = w_ij / deg_i`.
* `bias_partialHT_equal`: with `φ₁ = φ₀ = φ` the bias is `−φ mean_P b_eff,i`, with
  `b_eff,i = cut_i + ∑_{j same cluster} a_ij (1 − e_j)` (`effCutShare`,
  `effective_cut_share`); `bias_partialHT_equal_indep` says the arm probabilities cancel.
* The note's table, on a graph `G`: `bias_partialHT_uniform` (unit sampling at rate `q`:
  `mean g_T = (1 − q) c̄ + q (1 − q_T) b_n`, `mean g_C = q q_T b_n`),
  `bias_partialHT_wholeCluster` (`q = 1`, any `q_C`), `bias_partialHT_full` (`q_T = p`,
  `q_C = 1 − p`: M3's `bias_linearOutcome`, `−(φ₁(1−p) + φ₀ p) b_n`, and the same expectation as
  M1's `tauHat`), `bias_partialHT_unitSampling_equal` (`b_eff = (1 − q) c̄ + q b_n`), and
  for an excluded set `X`, `bias_partialHT_excluded` and `bias_partialHT_excluded_equal`.
* Correction to the note's table, row 4 (`gapT_excluded`, `gapC_excluded`): an excluded
  cross-cluster neighbor moves its `q_T` share from `g_C` to `g_T`; the two moves cancel only
  when `φ₁ = φ₀`.
-/
module

public import ExperimentLib.Results.Hajek.HajekExposure
public import Causalean.Experimentation.DesignBased.TwoStage

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Enrollment

/-! ### The three-arm cluster design with enrollment coins -/

/-- A cluster's [arm](goal): treatment, control, or out of the experiment. -/
inductive Arm
  | treat
  | control
  | out
  deriving DecidableEq

instance : Fintype Arm where
  elems := {.treat, .control, .out}
  complete x := by cases x <;> simp

lemma sum_arm (f : Arm → ℝ) : ∑ x, f x = f .treat + f .control + f .out := by
  change ∑ x ∈ ({.treat, .control, .out} : Finset Arm), f x = _
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]

/-- The [arm design of one cluster](goal): treatment with [probability `qT`](hyp:qT,hT), control
with [probability `qC`](hyp:qC,hC), and out otherwise, [with `qT + qC ≤ 1`](hyp:hTC). -/
def armDesign (qT qC : ℝ) (hT : 0 ≤ qT) (hC : 0 ≤ qC) (hTC : qT + qC ≤ 1) :
    FiniteDesign Arm where
  p x := match x with
    | .treat => qT
    | .control => qC
    | .out => 1 - qT - qC
  p_nonneg x := by cases x <;> dsimp only <;> linarith
  p_sum := by
    rw [sum_arm]
    change qT + qC + (1 - qT - qC) = 1
    ring

lemma armDesign_E (qT qC : ℝ) (hT : 0 ≤ qT) (hC : 0 ≤ qC) (hTC : qT + qC ≤ 1) (g : Arm → ℝ) :
    (armDesign qT qC hT hC hTC).E g
      = qT * g .treat + qC * g .control + (1 - qT - qC) * g .out := by
  unfold FiniteDesign.E
  rw [sum_arm]
  rfl

/-- The [indicator of the treatment arm](goal). -/
def armT (x : Arm) : ℝ := if x = .treat then 1 else 0

/-- The [indicator of the control arm](goal). -/
def armC (x : Arm) : ℝ := if x = .control then 1 else 0

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [partial-enrollment design](goal): every cluster independently draws its arm from
[`armDesign qT qC`](hyp:qT,qC,hT,hC,hTC), and independently every unit `j` is enrolled with
[probability `e j`](hyp:e,he0,he1). An outcome is the pair (cluster arms, enrollment coins). -/
noncomputable def enrollDesign (qT qC : ℝ) (hT : 0 ≤ qT) (hC : 0 ≤ qC) (hTC : qT + qC ≤ 1)
    (e : U → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1) :
    FiniteDesign ((C → Arm) × (U → Bool)) :=
  compoundCore (prodDesign fun _ : C => armDesign qT qC hT hC hTC)
    fun _ => bernoulliDesign e he0 he1

/-- `T_i`: [unit `i` is enrolled and its cluster is treated](goal), for [a clustering](hyp:clus). -/
def tInd (clus : U → C) (i : U) (ω : (C → Arm) × (U → Bool)) : ℝ :=
  armT (ω.1 (clus i)) * treatInd i ω.2

/-- `C_i`: [unit `i` is enrolled and its cluster is in control](goal), for [a
clustering](hyp:clus). -/
def cInd (clus : U → C) (i : U) (ω : (C → Arm) × (U → Bool)) : ℝ :=
  armC (ω.1 (clus i)) * treatInd i ω.2

/-- The [unit-level treatment](goal) under [a clustering](hyp:clus) and [an outcome of the
design](hyp:ω): only enrolled units of treated clusters are treated; everyone else, enrolled or
not, gets production. -/
def treated (clus : U → C) (ω : (C → Arm) × (U → Bool)) : U → Bool :=
  fun j => decide (ω.1 (clus j) = .treat) && ω.2 j

/-- The [analysis population](goal) `P = {i : e_i > 0}` of [enrollment
probabilities](hyp:e). -/
noncomputable def pop (e : U → ℝ) : Finset U := univ.filter fun i => 0 < e i

/-- The [mean over the analysis population](goal) `(1/|P|) ∑_{i∈P} f i` of [a unit
quantity](hyp:f). -/
noncomputable def meanP (e : U → ℝ) (f : U → ℝ) : ℝ :=
  (1 / ((pop e).card : ℝ)) * ∑ i ∈ pop e, f i

/-- The [partial-enrollment Horvitz–Thompson estimate](goal)
`(1/|P|) ∑_{i∈P} (T_i/(q_T e_i) − C_i/(q_C e_i)) Y_i` (`clustersel.enrollment.partial_ht`), for
[arm probabilities](hyp:qT,qC), [enrollment probabilities](hyp:e), [a clustering](hyp:clus),
[potential outcomes](hyp:μ) and [an outcome of the design](hyp:ω). -/
noncomputable def partialHT (qT qC : ℝ) (e : U → ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (ω : (C → Arm) × (U → Bool)) : ℝ :=
  meanP e fun i =>
    (tInd clus i ω / (qT * e i) - cInd clus i ω / (qC * e i)) * μ i (treated clus ω)

/-- The [GATE over the analysis population](goal): treating everyone versus no one, averaged
over `P` for [enrollment probabilities](hyp:e) and [potential outcomes](hyp:μ). -/
noncomputable def gateP (e : U → ℝ) (μ : U → (U → Bool) → ℝ) : ℝ :=
  meanP e fun i => μ i (fun _ => true) - μ i (fun _ => false)

/-- `E[S_i | T]`: the [expected exposure of an enrolled unit of a treated cluster](goal),
`∑_j a_ij e_j (1 if j shares i's cluster, else q_T)`, for [a clustering](hyp:clus),
[weights](hyp:a), [enrollment probabilities](hyp:e) and [the treatment-arm probability](hyp:qT).
`E_tInd_mul_expoShare` shows `E[T_i S_i] = E[T_i] · expoT`. -/
noncomputable def expoT (clus : U → C) (a : U → U → ℝ) (e : U → ℝ) (qT : ℝ) (i : U) : ℝ :=
  ∑ j, a i j * e j * (if clus j = clus i then 1 else qT)

/-- `E[S_i | C]`: the [expected exposure of an enrolled unit of a control cluster](goal),
`∑_j a_ij e_j (0 if j shares i's cluster, else q_T)`. `E_cInd_mul_expoShare` shows
`E[C_i S_i] = E[C_i] · expoC`. -/
noncomputable def expoC (clus : U → C) (a : U → U → ℝ) (e : U → ℝ) (qT : ℝ) (i : U) : ℝ :=
  ∑ j, a i j * e j * (if clus j = clus i then 0 else qT)

/-- The [row sum](goal) `∑_j a_ij` of [weights](hyp:a): the exposure when everyone is treated
(`c_i = 1[deg_i > 0]` for row-normalized weights). -/
noncomputable def rowSum (a : U → U → ℝ) (i : U) : ℝ := ∑ j, a i j

/-- `g_T,i = ∑_j a_ij − E[S_i | T]`: the [exposure a treated unit misses relative to
shipping](goal). -/
noncomputable def gapT (clus : U → C) (a : U → U → ℝ) (e : U → ℝ) (qT : ℝ) (i : U) : ℝ :=
  rowSum a i - expoT clus a e qT i

/-- `g_C,i = E[S_i | C]`: the [exposure a control unit receives](goal). -/
noncomputable def gapC (clus : U → C) (a : U → U → ℝ) (e : U → ℝ) (qT : ℝ) (i : U) : ℝ :=
  expoC clus a e qT i

/-- The [effective cut share of a unit](goal) `b_eff,i = cut_i + ∑_{j same cluster} a_ij (1 − e_j)`
(`clustersel.enrollment.effective_cut_share` before averaging), with `cut_i` the cross-cluster
share `crossShare`. It does not involve the arm probabilities. -/
noncomputable def effCutShare (clus : U → C) (a : U → U → ℝ) (e : U → ℝ) (i : U) : ℝ :=
  crossShare clus a i + ∑ j, if clus j = clus i then a i j * (1 - e j) else 0

/-! ### Moments of the design -/

section Moments

variable (qT qC : ℝ) (hT : 0 ≤ qT) (hC : 0 ≤ qC) (hTC : qT + qC ≤ 1)

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma E_armT : (armDesign qT qC hT hC hTC).E armT = qT := by
  rw [armDesign_E]; simp [armT]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma E_armC : (armDesign qT qC hT hC hTC).E armC = qC := by
  rw [armDesign_E]; simp [armC]

omit [Fintype U] [DecidableEq U] in
lemma E_arms_T (c : C) :
    (prodDesign fun _ : C => armDesign qT qC hT hC hTC).E (fun z => armT (z c)) = qT := by
  rw [FiniteDesign.E_prod_apply (fun _ : C => armDesign qT qC hT hC hTC) c armT, E_armT]

omit [Fintype U] [DecidableEq U] in
lemma E_arms_C (c : C) :
    (prodDesign fun _ : C => armDesign qT qC hT hC hTC).E (fun z => armC (z c)) = qC := by
  rw [FiniteDesign.E_prod_apply (fun _ : C => armDesign qT qC hT hC hTC) c armC, E_armC]

omit [Fintype U] [DecidableEq U] in
lemma E_arms_TT (c c' : C) :
    (prodDesign fun _ : C => armDesign qT qC hT hC hTC).E (fun z => armT (z c) * armT (z c'))
      = if c' = c then qT else qT * qT := by
  split_ifs with h
  · subst h
    have hsq : ∀ z : C → Arm, armT (z c') * armT (z c') = armT (z c') := fun z => by
      unfold armT; split_ifs <;> norm_num
    rw [FiniteDesign.E_congr _ hsq, E_arms_T]
  · rw [FiniteDesign.E_prod_apply₂ (fun _ : C => armDesign qT qC hT hC hTC) (Ne.symm h) armT armT,
      E_armT]

omit [Fintype U] [DecidableEq U] in
lemma E_arms_CT (c c' : C) :
    (prodDesign fun _ : C => armDesign qT qC hT hC hTC).E (fun z => armC (z c) * armT (z c'))
      = if c' = c then 0 else qC * qT := by
  split_ifs with h
  · subst h
    have h0 : ∀ z : C → Arm, armC (z c') * armT (z c') = (fun _ => (0 : ℝ)) z := fun z => by
      unfold armC armT; cases z c' <;> simp
    rw [FiniteDesign.E_congr _ h0, FiniteDesign.E_const]
  · rw [FiniteDesign.E_prod_apply₂ (fun _ : C => armDesign qT qC hT hC hTC) (Ne.symm h) armC armT,
      E_armT, E_armC]

/-- Independence of the two stages: [`E[f(arms) g(coins)] = E[f] E[g]`](goal). -/
lemma E_compoundCore_mul {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (D₁ : FiniteDesign Ω₁)
    (D₂ : FiniteDesign Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    (compoundCore D₁ fun _ => D₂).E (fun ω => f ω.1 * g ω.2) = D₁.E f * D₂.E g := by
  simp only [FiniteDesign.E, compoundCore, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => by ring

variable (e : U → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1) (clus : U → C)

lemma E_enroll_mul (f : (C → Arm) → ℝ) (g : (U → Bool) → ℝ) :
    (enrollDesign qT qC hT hC hTC e he0 he1).E (fun ω => f ω.1 * g ω.2)
      = (prodDesign fun _ : C => armDesign qT qC hT hC hTC).E f
        * (bernoulliDesign e he0 he1).E g :=
  E_compoundCore_mul _ _ f g

omit [Fintype C] [DecidableEq C] in
lemma E_coin (i : U) : (bernoulliDesign e he0 he1).E (treatInd i) = e i :=
  bernoulliDesign_E_treat e he0 he1 i

/-- [`E[T_i] = q_T e_i`](goal). -/
lemma E_tInd (i : U) :
    (enrollDesign qT qC hT hC hTC e he0 he1).E (tInd clus i) = qT * e i := by
  refine (E_enroll_mul qT qC hT hC hTC e he0 he1 (fun z => armT (z (clus i)))
    (treatInd i)).trans ?_
  rw [E_arms_T, E_coin]

/-- [`E[C_i] = q_C e_i`](goal). -/
lemma E_cInd (i : U) :
    (enrollDesign qT qC hT hC hTC e he0 he1).E (cInd clus i) = qC * e i := by
  refine (E_enroll_mul qT qC hT hC hTC e he0 he1 (fun z => armC (z (clus i)))
    (treatInd i)).trans ?_
  rw [E_arms_C, E_coin]

/-- For [two different units](hyp:hij), [`E[T_i T_j] = q_T e_i e_j` in the same cluster and
`q_T² e_i e_j` across clusters](goal). -/
lemma E_tInd_mul (i j : U) (hij : j ≠ i) :
    (enrollDesign qT qC hT hC hTC e he0 he1).E (fun ω => tInd clus i ω * tInd clus j ω)
      = qT * e i * e j * (if clus j = clus i then 1 else qT) := by
  have h : ∀ ω : (C → Arm) × (U → Bool), tInd clus i ω * tInd clus j ω
      = (armT (ω.1 (clus i)) * armT (ω.1 (clus j))) * (treatInd i ω.2 * treatInd j ω.2) :=
    fun ω => by unfold tInd; ring
  rw [FiniteDesign.E_congr _ h]
  refine (E_enroll_mul qT qC hT hC hTC e he0 he1 (fun z => armT (z (clus i)) * armT (z (clus j)))
    (fun E => treatInd i E * treatInd j E)).trans ?_
  rw [E_arms_TT, bernoulliDesign_E_treatInd_pair e he0 he1 (Ne.symm hij)]
  split_ifs <;> ring

/-- [`E[C_i T_j] = 0` in the same cluster and `q_C q_T e_i e_j` across clusters](goal), for
every pair of units. -/
lemma E_cInd_mul (i j : U) :
    (enrollDesign qT qC hT hC hTC e he0 he1).E (fun ω => cInd clus i ω * tInd clus j ω)
      = qC * e i * e j * (if clus j = clus i then 0 else qT) := by
  have h : ∀ ω : (C → Arm) × (U → Bool), cInd clus i ω * tInd clus j ω
      = (armC (ω.1 (clus i)) * armT (ω.1 (clus j))) * (treatInd i ω.2 * treatInd j ω.2) :=
    fun ω => by unfold cInd tInd; ring
  rw [FiniteDesign.E_congr _ h]
  refine (E_enroll_mul qT qC hT hC hTC e he0 he1 (fun z => armC (z (clus i)) * armT (z (clus j)))
    (fun E => treatInd i E * treatInd j E)).trans ?_
  rw [E_arms_CT]
  split_ifs with hc
  · ring
  · have hij : i ≠ j := fun h => hc (h ▸ rfl)
    rw [bernoulliDesign_E_treatInd_pair e he0 he1 hij]
    ring

end Moments

/-! ### Expectation and bias -/

section Bias

variable (clus : U → C) (a : U → U → ℝ) (α τ : U → ℝ) (φ₁ φ₀ : ℝ)

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma treated_ind (ω : (C → Arm) × (U → Bool)) (j : U) :
    (if treated clus ω j then (1 : ℝ) else 0) = tInd clus j ω := by
  unfold treated tInd armT treatInd
  cases ω.1 (clus j) <;> cases ω.2 j <;> simp

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma tInd_cInd_cases (i : U) (ω : (C → Arm) × (U → Bool)) :
    (tInd clus i ω = 1 ∧ cInd clus i ω = 0) ∨ (tInd clus i ω = 0 ∧ cInd clus i ω = 1)
      ∨ (tInd clus i ω = 0 ∧ cInd clus i ω = 0) := by
  unfold tInd cInd armT armC treatInd
  cases ω.1 (clus i) <;> cases ω.2 i <;> simp

/-- **`expoT` is `E[S_i | T_i = 1]`**: for [weights without self-loops](hyp:ha),
[`E[T_i S_i] = q_T e_i · expoT_i`](goal), and `E[T_i] = q_T e_i` (`E_tInd`). -/
lemma E_tInd_mul_expoShare (qT qC : ℝ) (hT : 0 ≤ qT) (hC : 0 ≤ qC) (hTC : qT + qC ≤ 1)
    (e : U → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1) (ha : ∀ i, a i i = 0) (i : U) :
    (enrollDesign qT qC hT hC hTC e he0 he1).E
        (fun ω => tInd clus i ω * expoShare a i (treated clus ω))
      = qT * e i * expoT clus a e qT i := by
  have h : ∀ ω : (C → Arm) × (U → Bool), tInd clus i ω * expoShare a i (treated clus ω)
      = ∑ j, a i j * (tInd clus i ω * tInd clus j ω) := fun ω => by
    unfold expoShare
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [treated_ind]; ring
  rw [FiniteDesign.E_congr _ h, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_const_mul]
  unfold expoT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [ha]
  · rw [E_tInd_mul qT qC hT hC hTC e he0 he1 clus i j hj]; ring

/-- **`expoC` is `E[S_i | C_i = 1]`**: [`E[C_i S_i] = q_C e_i · expoC_i`](goal), and
`E[C_i] = q_C e_i` (`E_cInd`). -/
lemma E_cInd_mul_expoShare (qT qC : ℝ) (hT : 0 ≤ qT) (hC : 0 ≤ qC) (hTC : qT + qC ≤ 1)
    (e : U → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1) (i : U) :
    (enrollDesign qT qC hT hC hTC e he0 he1).E
        (fun ω => cInd clus i ω * expoShare a i (treated clus ω))
      = qC * e i * expoC clus a e qT i := by
  have h : ∀ ω : (C → Arm) × (U → Bool), cInd clus i ω * expoShare a i (treated clus ω)
      = ∑ j, a i j * (cInd clus i ω * tInd clus j ω) := fun ω => by
    unfold expoShare
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [treated_ind]; ring
  rw [FiniteDesign.E_congr _ h, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_const_mul, E_cInd_mul qT qC hT hC hTC e he0 he1 clus]
  unfold expoC
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- Pointwise, a unit's Horvitz–Thompson term under the linear model is linear in `T_i`, `C_i`
and the products `T_i T_j`, `C_i T_j`. -/
lemma integrand_eq (qT qC : ℝ) (e : U → ℝ) (i : U) (ω : (C → Arm) × (U → Bool)) :
    (tInd clus i ω / (qT * e i) - cInd clus i ω / (qC * e i))
        * linearOutcomeW a α τ φ₁ φ₀ i (treated clus ω)
      = (α i + τ i) / (qT * e i) * tInd clus i ω
        + φ₁ / (qT * e i) * ∑ j, a i j * (tInd clus i ω * tInd clus j ω)
        - α i / (qC * e i) * cInd clus i ω
        - φ₀ / (qC * e i) * ∑ j, a i j * (cInd clus i ω * tInd clus j ω) := by
  simp only [linearOutcomeW, expoShare, treated_ind clus ω]
  rcases tInd_cInd_cases clus i ω with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_div,
      sub_zero, zero_sub, sub_self, add_zero] <;>
    ring

variable (qT qC : ℝ) (hT : 0 < qT) (hC : 0 < qC) (hTC : qT + qC ≤ 1)
  (e : U → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1)

/-- Expectation of one enrolled unit's Horvitz–Thompson term under the linear model:
[`τ_i + φ₁ E[S_i | T] − φ₀ E[S_i | C]`](goal), for [weights without self-loops](hyp:ha) and
[a unit with positive enrollment probability](hyp:hei). -/
lemma E_integrand (ha : ∀ i, a i i = 0) (i : U) (hei : 0 < e i) :
    (enrollDesign qT qC hT.le hC.le hTC e he0 he1).E (fun ω =>
        (tInd clus i ω / (qT * e i) - cInd clus i ω / (qC * e i))
          * linearOutcomeW a α τ φ₁ φ₀ i (treated clus ω))
      = τ i + φ₁ * expoT clus a e qT i - φ₀ * expoC clus a e qT i := by
  have hT' := hT.ne'
  have hC' := hC.ne'
  have he' := hei.ne'
  rw [FiniteDesign.E_congr _ (integrand_eq clus a α τ φ₁ φ₀ qT qC e i)]
  simp only [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_sum,
    E_tInd qT qC hT.le hC.le hTC e he0 he1 clus, E_cInd qT qC hT.le hC.le hTC e he0 he1 clus,
    E_cInd_mul qT qC hT.le hC.le hTC e he0 he1 clus]
  have hTT : ∀ j, a i j * (enrollDesign qT qC hT.le hC.le hTC e he0 he1).E
      (fun ω => tInd clus i ω * tInd clus j ω)
      = a i j * (qT * e i * e j * (if clus j = clus i then 1 else qT)) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [ha]
    · rw [E_tInd_mul qT qC hT.le hC.le hTC e he0 he1 clus i j hj]
  rw [Finset.sum_congr rfl fun j _ => hTT j]
  have hs1 : ∑ j, a i j * (qT * e i * e j * (if clus j = clus i then 1 else qT))
      = qT * e i * expoT clus a e qT i := by
    unfold expoT; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hs2 : ∑ j, a i j * (qC * e i * e j * (if clus j = clus i then 0 else qT))
      = qC * e i * expoC clus a e qT i := by
    unfold expoC; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs1, hs2]
  field_simp
  ring

/-- **Expectation of the partial-enrollment estimator.** Under [the linear exposure model with
weights without self-loops](hyp:ha) and [positive arm probabilities with
`qT + qC ≤ 1`](hyp:hT,hC,hTC), [`E τ̂ = mean_P (τ_i + φ₁ E[S_i | T] − φ₀ E[S_i | C])`](goal). -/
theorem E_partialHT (ha : ∀ i, a i i = 0) :
    (enrollDesign qT qC hT.le hC.le hTC e he0 he1).E
        (partialHT qT qC e clus (linearOutcomeW a α τ φ₁ φ₀))
      = meanP e fun i => τ i + φ₁ * expoT clus a e qT i - φ₀ * expoC clus a e qT i := by
  unfold partialHT meanP
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    E_integrand clus a α τ φ₁ φ₀ qT qC hT hC hTC e he0 he1 ha i (Finset.mem_filter.mp hi).2

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- [The GATE over `P` under the linear model is `mean_P (τ_i + φ₁ ∑_j a_ij)`](goal). -/
lemma gateP_linearOutcomeW (e : U → ℝ) :
    gateP e (linearOutcomeW a α τ φ₁ φ₀) = meanP e fun i => τ i + φ₁ * rowSum a i := by
  unfold gateP meanP
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [linearOutcomeW, expoShare, rowSum]
  ring

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma neg_combo (s : Finset U) (c φ₁ φ₀ : ℝ) (f g : U → ℝ) :
    -(φ₁ * (c * ∑ i ∈ s, f i) + φ₀ * (c * ∑ i ∈ s, g i))
      = -c * ∑ i ∈ s, (φ₁ * f i + φ₀ * g i) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma meanP_add (e f g : U → ℝ) : meanP e (fun i => f i + g i) = meanP e f + meanP e g := by
  unfold meanP; rw [Finset.sum_add_distrib]; ring

/-- **Exact bias under partial enrollment** (`clustersel.enrollment.partial_bias`). For [the
linear exposure model with weights without self-loops](hyp:ha) and [positive arm probabilities
with `qT + qC ≤ 1`](hyp:hT,hC,hTC), [the bias for the GATE over `P` is
`−(φ₁ mean_P g_T + φ₀ mean_P g_C)`](goal). -/
theorem bias_partialHT (ha : ∀ i, a i i = 0) :
    (enrollDesign qT qC hT.le hC.le hTC e he0 he1).E
        (partialHT qT qC e clus (linearOutcomeW a α τ φ₁ φ₀))
      - gateP e (linearOutcomeW a α τ φ₁ φ₀)
      = -(φ₁ * meanP e (gapT clus a e qT) + φ₀ * meanP e (gapC clus a e qT)) := by
  rw [E_partialHT clus a α τ φ₁ φ₀ qT qC hT hC hTC e he0 he1 ha, gateP_linearOutcomeW]
  unfold meanP
  have h : ∀ i, (τ i + φ₁ * expoT clus a e qT i - φ₀ * expoC clus a e qT i)
      - (τ i + φ₁ * rowSum a i) = -(φ₁ * gapT clus a e qT i + φ₀ * gapC clus a e qT i) :=
    fun i => by unfold gapT gapC; ring
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [DecidableEq U] [Fintype C] in
/-- [`g_T + g_C` is the effective cut share](goal): the arm probability `qT` cancels. -/
lemma gapT_add_gapC (e : U → ℝ) (qT : ℝ) (i : U) :
    gapT clus a e qT i + gapC clus a e qT i = effCutShare clus a e i := by
  unfold gapT gapC rowSum expoT expoC effCutShare crossShare
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- **Equal spillovers** (`effective_cut_share`). With [`φ₁ = φ₀ = φ`](goal), the bias is
[`−φ mean_P b_eff`](goal), with `b_eff,i = cut_i + ∑_{j same cluster} a_ij (1 − e_j)`. -/
theorem bias_partialHT_equal (φ : ℝ) (ha : ∀ i, a i i = 0) :
    (enrollDesign qT qC hT.le hC.le hTC e he0 he1).E
        (partialHT qT qC e clus (linearOutcomeW a α τ φ φ))
      - gateP e (linearOutcomeW a α τ φ φ)
      = -φ * meanP e (effCutShare clus a e) := by
  rw [bias_partialHT clus a α τ φ φ qT qC hT hC hTC e he0 he1 ha, ← mul_add, ← meanP_add]
  simp only [gapT_add_gapC]
  ring

/-- **The arm probabilities cancel with equal spillovers.** Two designs with [any positive arm
probabilities](hyp:hT,hC,hTC,hT',hC',hTC') and the same enrollment probabilities have [the same
bias](goal): a 5%/5% test has the bias of a 50/50 test. -/
theorem bias_partialHT_equal_indep (φ : ℝ) (ha : ∀ i, a i i = 0) (qT' qC' : ℝ) (hT' : 0 < qT')
    (hC' : 0 < qC') (hTC' : qT' + qC' ≤ 1) :
    (enrollDesign qT qC hT.le hC.le hTC e he0 he1).E
        (partialHT qT qC e clus (linearOutcomeW a α τ φ φ))
      - gateP e (linearOutcomeW a α τ φ φ)
      = (enrollDesign qT' qC' hT'.le hC'.le hTC' e he0 he1).E
        (partialHT qT' qC' e clus (linearOutcomeW a α τ φ φ))
      - gateP e (linearOutcomeW a α τ φ φ) := by
  rw [bias_partialHT_equal clus a α τ qT qC hT hC hTC e he0 he1 φ ha,
    bias_partialHT_equal clus a α τ qT' qC' hT' hC' hTC' e he0 he1 φ ha]

end Bias

/-! ### The Python's weights `a_ij = w_ij / deg_i` -/

section Weighted

/-- The [weighted degree](goal) `deg_i = ∑_j w_ij` of [edge weights](hyp:w). -/
noncomputable def wdeg (w : U → U → ℝ) (i : U) : ℝ := ∑ j, w i j

/-- The [row-normalized weights](goal) `w_ij / deg_i` (zero for a unit with `deg_i = 0`), so
`S_i = ∑_j w_ij D_j / deg_i` as in `clustersel.enrollment`. -/
noncomputable def wShare (w : U → U → ℝ) (i j : U) : ℝ := w i j / wdeg w i

variable (clus : U → C) (w : U → U → ℝ) (α τ : U → ℝ) (φ₁ φ₀ : ℝ)
  (qT qC : ℝ) (hT : 0 < qT) (hC : 0 < qC) (hTC : qT + qC ≤ 1)
  (e : U → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1)

omit [DecidableEq U] in
lemma rowSum_wShare (i : U) : rowSum (wShare w) i = if wdeg w i = 0 then 0 else 1 := by
  unfold rowSum wShare
  rw [← Finset.sum_div]
  change wdeg w i / wdeg w i = _
  split_ifs with h
  · rw [h, zero_div]
  · exact div_self h

/-- **The note's formula verbatim** (`docs/notes/extensions-results.md` §1, `exposure_gaps`). For
[edge weights without self-loops](hyp:hw), `deg_i = ∑_j w_ij`, `c_i = 1[deg_i ≠ 0]` and
`same_ij = 1[j shares i's cluster]`, the bias is
[`−(1/|P|) ∑_{i∈P} (φ₁ (c_i − E[S_i | T]) + φ₀ E[S_i | C])`](goal) with
`E[S_i | T] = ∑_j w_ij e_j (same_ij + (1 − same_ij) q_T)/deg_i` and
`E[S_i | C] = ∑_j w_ij e_j (1 − same_ij) q_T/deg_i`. -/
theorem bias_partialHT_weighted (hw : ∀ i, w i i = 0) :
    (enrollDesign qT qC hT.le hC.le hTC e he0 he1).E
        (partialHT qT qC e clus (linearOutcomeW (wShare w) α τ φ₁ φ₀))
      - gateP e (linearOutcomeW (wShare w) α τ φ₁ φ₀)
      = -(1 / ((pop e).card : ℝ)) * ∑ i ∈ pop e,
          (φ₁ * ((if wdeg w i = 0 then 0 else 1)
              - (∑ j, w i j * e j * ((if clus j = clus i then 1 else 0)
                  + (1 - (if clus j = clus i then 1 else 0)) * qT)) / wdeg w i)
            + φ₀ * ((∑ j, w i j * e j * ((1 - (if clus j = clus i then 1 else 0)) * qT))
                / wdeg w i)) := by
  have ha : ∀ i, wShare w i i = 0 := fun i => by simp [wShare, hw i]
  rw [bias_partialHT clus (wShare w) α τ φ₁ φ₀ qT qC hT hC hTC e he0 he1 ha]
  unfold meanP gapT gapC
  have hT' : ∀ i, expoT clus (wShare w) e qT i = (∑ j, w i j * e j
      * ((if clus j = clus i then 1 else 0) + (1 - (if clus j = clus i then 1 else 0)) * qT))
        / wdeg w i := by
    intro i
    unfold expoT wShare
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hC' : ∀ i, expoC clus (wShare w) e qT i
      = (∑ j, w i j * e j * ((1 - (if clus j = clus i then 1 else 0)) * qT)) / wdeg w i := by
    intro i
    unfold expoC wShare
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  simp only [hT', hC', rowSum_wShare]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end Weighted

/-! ### Special cases on a graph (the note's table) -/

section Table

variable (clus : U → C) (a : U → U → ℝ)

omit [DecidableEq U] [Fintype C] in
/-- Uniform enrollment at [rate `q`](hyp:q):
[`g_T,i = (1 − q) ∑_j a_ij + q (1 − q_T) cut_i`](goal). -/
lemma gapT_const (q qT : ℝ) (i : U) :
    gapT clus a (fun _ => q) qT i = (1 - q) * rowSum a i + q * (1 - qT) * crossShare clus a i := by
  unfold gapT rowSum expoT crossShare
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

omit [DecidableEq U] [Fintype C] in
/-- Uniform enrollment at [rate `q`](hyp:q): [`g_C,i = q q_T cut_i`](goal). -/
lemma gapC_const (q qT : ℝ) (i : U) :
    gapC clus a (fun _ => q) qT i = q * qT * crossShare clus a i := by
  unfold gapC expoC crossShare
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

omit [DecidableEq U] in
lemma pop_const {q : ℝ} (hq : 0 < q) : pop (fun _ : U => q) = univ := by
  unfold pop; exact Finset.filter_true_of_mem fun _ _ => hq

omit [DecidableEq U] in
lemma meanP_const {q : ℝ} (hq : 0 < q) (f : U → ℝ) :
    meanP (fun _ => q) f = (1 / (Fintype.card U : ℝ)) * ∑ i, f i := by
  unfold meanP; rw [pop_const hq, Finset.card_univ]

/-- The [share of units with at least one neighbor](goal) `c̄` in [a graph](hyp:G). -/
noncomputable def cbar (G : Graph U) : ℝ :=
  ((univ.filter fun i => (G.N i).Nonempty).card : ℝ) / (Fintype.card U : ℝ)

omit [Fintype U] [Fintype C] in
lemma shareW_diag (G : Graph U) (i : U) : G.shareW i i = 0 := by
  simp [Graph.shareW, G.irrefl i]

omit [Fintype C] in
lemma crossShare_shareW (G : Graph U) (i : U) :
    crossShare clus G.shareW i = (G.cut clus i : ℝ) / G.degC i := by
  unfold crossShare Graph.shareW Graph.cut
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ G.N i)]
  rw [Finset.sum_eq_zero (s := univ.filter fun j => j ∉ G.N i) fun j hj => by
    simp [(Finset.mem_filter.mp hj).2], add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [hj, if_true]
  split_ifs <;> simp_all

lemma rowSum_shareW (G : Graph U) (i : U) :
    rowSum G.shareW i = ((G.N i).card : ℝ) / G.degC i := by
  unfold rowSum Graph.shareW
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one_div]

lemma mean_rowSum_shareW (G : Graph U) :
    (1 / (Fintype.card U : ℝ)) * ∑ i, rowSum G.shareW i = cbar G := by
  have hterm : ∀ i, rowSum G.shareW i = if (G.N i).Nonempty then 1 else 0 := by
    intro i
    rw [rowSum_shareW]
    split_ifs with hne
    · have h1 : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast hne.card_pos
      rw [Graph.degC, max_eq_right h1, div_self (by linarith)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  simp only [hterm, Finset.sum_boole, cbar]
  ring

omit [Fintype C] in
lemma mean_crossShare_shareW (G : Graph U) :
    (1 / (Fintype.card U : ℝ)) * ∑ i, crossShare clus G.shareW i = G.bn clus := by
  simp only [crossShare_shareW, Graph.bn]

variable (α : U → ℝ) (τd φ₁ φ₀ : ℝ) (qT qC : ℝ) (hT : 0 < qT) (hC : 0 < qC) (hTC : qT + qC ≤ 1)

/-- **Unit-level sampling at rate `q`** (the note's table, row 3). On [a graph](hyp:G) with
[every unit enrolled with probability `q ∈ (0, 1]`](hyp:hq0,hq1), the bias of the
partial-enrollment estimator for the library's linear exposure model is
[`−(φ₁ ((1 − q) c̄ + q (1 − q_T) b_n) + φ₀ q q_T b_n)`](goal):
`mean g_T = (1 − q) c̄ + q (1 − q_T) b_n`
and `mean g_C = q q_T b_n`. -/
theorem bias_partialHT_uniform (G : Graph U) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (enrollDesign qT qC hT.le hC.le hTC (fun _ : U => q) (fun _ => hq0.le) (fun _ => hq1)).E
        (partialHT qT qC (fun _ => q) clus (linearOutcome G α τd φ₁ φ₀))
      - gateP (fun _ => q) (linearOutcome G α τd φ₁ φ₀)
      = -(φ₁ * ((1 - q) * cbar G + q * (1 - qT) * G.bn clus) + φ₀ * (q * qT * G.bn clus)) := by
  rw [linearOutcome_eq_linearOutcomeW,
    bias_partialHT clus G.shareW α (fun _ => τd) φ₁ φ₀ qT qC hT hC hTC (fun _ => q)
      (fun _ => hq0.le) (fun _ => hq1) (shareW_diag G)]
  rw [meanP_const hq0, meanP_const hq0]
  simp only [gapT_const, gapC_const]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← mean_rowSum_shareW G, ← mean_crossShare_shareW clus G]
  ring

/-- **Whole-cluster enrollment** (the note's table, row 2). With [every unit of an enrolled
cluster measured](goal) (`e ≡ 1`) and any arm probabilities, the bias is
[`−(φ₁ (1 − q_T) + φ₀ q_T) b_n`](goal): `mean g_T = (1 − q_T) b_n`, `mean g_C = q_T b_n`. -/
theorem bias_partialHT_wholeCluster (G : Graph U) :
    (enrollDesign qT qC hT.le hC.le hTC (fun _ : U => (1 : ℝ)) (fun _ => zero_le_one)
        (fun _ => le_rfl)).E
        (partialHT qT qC (fun _ => 1) clus (linearOutcome G α τd φ₁ φ₀))
      - gateP (fun _ => 1) (linearOutcome G α τd φ₁ φ₀)
      = -(φ₁ * (1 - qT) + φ₀ * qT) * G.bn clus := by
  rw [bias_partialHT_uniform clus α τd φ₁ φ₀ qT qC hT hC hTC G 1 one_pos le_rfl]
  ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma gateP_one (μ : U → (U → Bool) → ℝ) : gateP (fun _ => 1) μ = gate μ := by
  unfold gateP gate
  rw [meanP_const one_pos]

/-- **Full enrollment recovers M3** (the note's table, row 1). With `e ≡ 1`, [`q_T = p` and
`q_C = 1 − p`](hyp:hp0,hp1), the partial-enrollment estimator has [the same expectation as M1's
`tauHat` and the same bias, `−(φ₁ (1 − p) + φ₀ p) b_n` (`bias_linearOutcome`)](goal). -/
theorem bias_partialHT_full (G : Graph U) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ((enrollDesign p (1 - p) hp0.le (by linarith) (by linarith) (fun _ : U => (1 : ℝ))
        (fun _ => zero_le_one) (fun _ => le_rfl)).E
        (partialHT p (1 - p) (fun _ => 1) clus (linearOutcome G α τd φ₁ φ₀))
      = (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linearOutcome G α τd φ₁ φ₀)))
    ∧ (enrollDesign p (1 - p) hp0.le (by linarith) (by linarith) (fun _ : U => (1 : ℝ))
        (fun _ => zero_le_one) (fun _ => le_rfl)).E
        (partialHT p (1 - p) (fun _ => 1) clus (linearOutcome G α τd φ₁ φ₀))
      - gateP (fun _ => 1) (linearOutcome G α τd φ₁ φ₀)
      = -(φ₁ * (1 - p) + φ₀ * p) * G.bn clus := by
  have hb := bias_partialHT_wholeCluster clus α τd φ₁ φ₀ p (1 - p) hp0 (by linarith)
    (by linarith) G
  have hm := bias_linearOutcome G clus α τd φ₁ φ₀ p hp0 hp1
  rw [gateP_one] at hb
  refine ⟨?_, by rw [gateP_one]; exact hb⟩
  linarith

/-- **Unit-level sampling with equal spillovers** (the note's table, row 3, last column). With
[every unit enrolled with probability `q ∈ (0, 1]`](hyp:hq0,hq1) and `φ₁ = φ₀ = φ`, the bias is
[`−φ ((1 − q) c̄ + q b_n)`](goal), whatever the arm probabilities. Inside one cluster (`b_n = 0`)
it is still `−φ (1 − q) c̄`. -/
theorem bias_partialHT_unitSampling_equal (G : Graph U) (φ q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (enrollDesign qT qC hT.le hC.le hTC (fun _ : U => q) (fun _ => hq0.le) (fun _ => hq1)).E
        (partialHT qT qC (fun _ => q) clus (linearOutcome G α τd φ φ))
      - gateP (fun _ => q) (linearOutcome G α τd φ φ)
      = -φ * ((1 - q) * cbar G + q * G.bn clus) := by
  rw [bias_partialHT_uniform clus α τd φ φ qT qC hT hC hTC G q hq0 hq1]
  ring

omit [Fintype C] [DecidableEq C] in
lemma sum_mem_eq (X : Finset U) (f : U → ℝ) :
    ∑ j ∈ X, f j = ∑ j, if j ∈ X then f j else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

omit [Fintype C] in
/-- An [excluded set `X`](hyp:X) (everyone else always enrolled):
[`g_T,i = (1 − q_T) cut_i + ∑_{j∈X, same cluster} a_ij + q_T ∑_{j∈X, other cluster} a_ij`](goal).
Next to full enrollment, `g_T` gains the within-cluster edges to `X` and `q_T` times the
cross-cluster edges to `X`. -/
lemma gapT_excluded (X : Finset U) (qT : ℝ) (i : U) :
    gapT clus a (fun j => if j ∈ X then 0 else 1) qT i
      = (1 - qT) * crossShare clus a i + ∑ j ∈ X, (if clus j = clus i then a i j else 0)
        + qT * ∑ j ∈ X, (if clus j = clus i then 0 else a i j) := by
  unfold gapT rowSum expoT crossShare
  rw [sum_mem_eq X, sum_mem_eq X, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by dsimp only; split_ifs <;> ring

omit [Fintype C] in
/-- An [excluded set `X`](hyp:X): [`g_C,i = q_T (cut_i − ∑_{j∈X, other cluster} a_ij)`](goal).
Next to full enrollment, `g_C` loses `q_T` times the cross-cluster edges to `X`. -/
lemma gapC_excluded (X : Finset U) (qT : ℝ) (i : U) :
    gapC clus a (fun j => if j ∈ X then 0 else 1) qT i
      = qT * (crossShare clus a i - ∑ j ∈ X, (if clus j = clus i then 0 else a i j)) := by
  unfold gapC expoC crossShare
  rw [sum_mem_eq X, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by dsimp only; split_ifs <;> ring

omit [Fintype C] [DecidableEq C] in
lemma pop_excluded (X : Finset U) : pop (fun j : U => if j ∈ X then (0 : ℝ) else 1) = Xᶜ := by
  ext j; by_cases hj : j ∈ X <;> simp [pop, hj]

/-- **An excluded set, any spillovers** (the note's table, row 4). If [the units of `X` are never
enrolled and everyone else always is](goal), the bias is
[`−(1/|Xᶜ|) ∑_{i∉X} (φ₁ g_T,i + φ₀ g_C,i)`](goal) with `g_T` and `g_C` as in `gapT_excluded` and
`gapC_excluded`. The `q_T` share of the cross-cluster edges to `X` moves from `g_C` to `g_T`,
so it cancels only when `φ₁ = φ₀`. -/
theorem bias_partialHT_excluded (τ : U → ℝ) (ha : ∀ i, a i i = 0) (X : Finset U) :
    (enrollDesign qT qC hT.le hC.le hTC (fun j => if j ∈ X then 0 else 1)
        (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)).E
        (partialHT qT qC (fun j => if j ∈ X then 0 else 1) clus (linearOutcomeW a α τ φ₁ φ₀))
      - gateP (fun j => if j ∈ X then 0 else 1) (linearOutcomeW a α τ φ₁ φ₀)
      = -(1 / (Xᶜ.card : ℝ)) * ∑ i ∈ Xᶜ,
          (φ₁ * ((1 - qT) * crossShare clus a i
              + ∑ j ∈ X, (if clus j = clus i then a i j else 0)
              + qT * ∑ j ∈ X, (if clus j = clus i then 0 else a i j))
            + φ₀ * (qT * (crossShare clus a i
              - ∑ j ∈ X, (if clus j = clus i then 0 else a i j)))) := by
  rw [bias_partialHT clus a α τ φ₁ φ₀ qT qC hT hC hTC _ _ _ ha]
  unfold meanP
  rw [pop_excluded, neg_combo]
  simp only [gapT_excluded, gapC_excluded]

/-- **An excluded set** (the note's table, row 4, last column). If [the units of `X` are never
enrolled and everyone else always is](goal), then `P` is the complement of `X` and, with
`φ₁ = φ₀ = φ`, the bias is [`−φ mean_{i∉X} (cut_i + ∑_{j∈X, same cluster} a_ij)`](goal). -/
theorem bias_partialHT_excluded_equal (τ : U → ℝ) (φ : ℝ) (ha : ∀ i, a i i = 0)
    (X : Finset U) :
    (enrollDesign qT qC hT.le hC.le hTC (fun j => if j ∈ X then 0 else 1)
        (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)).E
        (partialHT qT qC (fun j => if j ∈ X then 0 else 1) clus (linearOutcomeW a α τ φ φ))
      - gateP (fun j => if j ∈ X then 0 else 1) (linearOutcomeW a α τ φ φ)
      = -φ * ((1 / (Xᶜ.card : ℝ)) * ∑ i ∈ Xᶜ,
          (crossShare clus a i + ∑ j ∈ X, if clus j = clus i then a i j else 0)) := by
  rw [bias_partialHT_equal clus a α τ qT qC hT hC hTC _ _ _ φ ha]
  unfold meanP
  rw [pop_excluded]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold effCutShare
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ X), Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := univ.filter fun j => j ∉ X) fun j hj => by
    simp [(Finset.mem_filter.mp hj).2], add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

end Table

end Enrollment
end ExperimentLib
