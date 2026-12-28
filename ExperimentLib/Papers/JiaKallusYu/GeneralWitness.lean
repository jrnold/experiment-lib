/-
Jia, Kallus & Yu (arXiv:2312.15574v6): a realization of the paper's model that satisfies every
hypothesis of `Realization.var_le` and `Realization.mse_le`, so that neither is vacuous.

The setting is `W.S`: two units in one cluster, each a neighbour of the other, `T = 4`, `ℓ = 2`,
the fair design. The state of a unit after a round is the unit's own treatment in that round,
the initial state is control, and the outcome is the state plus noise. The noise is `±1` with
probability 1/2 at one unit-round and zero elsewhere (`σ² = 1`). The global effect is 1. One
transition forgets the state entirely, so rapid mixing holds for every `t_mix > 0`; `W.M` in
`Witness.lean` is the finite witness with serially correlated states.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.General
public import ExperimentLib.Papers.JiaKallusYu.Witness
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace JiaKallusYu
namespace GW

/-- The [state model of the witness](goal): the next state is the unit's current treatment. -/
noncomputable def Q : StateModel W.S Bool where
  init := fun _ => Measure.dirac false
  init_prob := fun _ => inferInstance
  P := fun i _ v => Kernel.const Bool (Measure.dirac (v i))
  P_markov := fun _ _ _ => inferInstance
  P_local := fun i _ v v' h => by rw [h i (by simp)]
  μ := fun _ _ _ s => if s then 1 else 0
  μ_meas := fun _ _ _ => measurable_of_countable _
  μ_mem := fun _ _ _ s => by split_ifs <;> norm_num
  μ_local := fun _ _ _ _ _ => rfl

/-- [One transition forgets the state](goal), so the contraction holds at every rate `ρ ≥ 0`. -/
lemma contraction {ρ : ℝ} (hρ : 0 ≤ ρ) : Q.Contraction ρ := by
  intro i n v f g hf hg
  have h : ∀ ξ : Measure Bool, IsProbabilityMeasure ξ → Q.P i n v ∘ₘ ξ = Measure.dirac (v i) := by
    intro ξ _
    change Kernel.const Bool (Measure.dirac (v i)) ∘ₘ ξ = _
    rw [Measure.const_comp, measure_univ, one_smul]
  rw [h f hf, h g hg, dTV_self]
  exact mul_nonneg hρ (dTV_nonneg _ _)

/-- The [state path given the treatment matrix](goal). -/
noncomputable def path (w : Fin 2 → Fin W.S.T → Bool) (i : Fin 2) : ℕ → Bool
  | 0 => false
  | n + 1 => Markov.col w n i

/-- The [law of the sign of the noise](goal): `±1` with probability 1/2 each. -/
noncomputable def coin : Measure Bool :=
  (ENNReal.ofReal (1 / 2)) • Measure.dirac true + (ENNReal.ofReal (1 / 2)) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

lemma integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  unfold coin
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]; ring

/-- The [environment](goal): the state paths and the sign of the noise. -/
abbrev Env : Type := (Fin 2 → ℕ → Bool) × Bool

/-- The [noise](goal): `±1` at unit 0 and round 0, zero elsewhere. -/
def noise (i : Fin 2) (t : Fin W.S.T) (e : Env) : ℝ :=
  if i = 0 ∧ t.val = 0 then (if e.2 then 1 else -1) else 0

/-- The [law of the environment given the treatment matrix](goal). -/
noncomputable def law (w : Fin 2 → Fin W.S.T → Bool) : Measure Env :=
  (Measure.dirac (path w)).prod coin

instance (w : Fin 2 → Fin W.S.T → Bool) : IsProbabilityMeasure (law w) := by
  unfold law; infer_instance

lemma noise_meas (i : Fin 2) (t : Fin W.S.T) : Measurable (noise i t) := by
  unfold noise
  split_ifs
  · exact (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else -1).comp measurable_snd
  · exact measurable_const

lemma abs_noise_le (i : Fin 2) (t : Fin W.S.T) (e : Env) : |noise i t e| ≤ 1 := by
  unfold noise; split_ifs <;> simp

lemma states_eq : MeasurableSpace.comap (fun (e : Env) i n => e.1 i n) inferInstance
    = MeasurableSpace.comap (Prod.fst : Env → Fin 2 → ℕ → Bool) inferInstance := rfl

/-- [A function of the sign](hyp:g) is [independent of the states, so its conditional mean is its
mean](goal). -/
lemma condExp_sign (w : Fin 2 → Fin W.S.T → Bool) (g : Bool → ℝ) :
    (law w)[fun e => g e.2 | MeasurableSpace.comap (fun (e : Env) i n => e.1 i n) inferInstance]
      =ᵐ[law w] fun _ => (g true + g false) / 2 := by
  have hind : IndepFun (Prod.snd : Env → Bool) (Prod.fst : Env → Fin 2 → ℕ → Bool) (law w) :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm
  have h := condExp_indep_eq (μ := law w) (f := fun e : Env => g e.2)
    (m₁ := MeasurableSpace.comap (Prod.snd : Env → Bool) inferInstance)
    (m₂ := MeasurableSpace.comap (Prod.fst : Env → Fin 2 → ℕ → Bool) inferInstance)
    measurable_snd.comap_le measurable_fst.comap_le
    ((measurable_of_countable g).comp (comap_measurable _)).stronglyMeasurable hind
  rw [states_eq]
  refine h.trans (.of_forall fun _ => ?_)
  have : ∫ e, g e.2 ∂law w = ∫ b, g b ∂coin := by
    unfold law
    rw [← integral_map (φ := Prod.snd) measurable_snd.aemeasurable
      (measurable_of_countable g).aestronglyMeasurable]
    congr 1
    exact Measure.snd_prod
  simp only [this, integral_coin]

/-- The [realization](goal) with these states and this noise, `σ² = 1`. -/
noncomputable def R : Realization Q 1 Env where
  κ := law
  prob := fun _ => inferInstance
  X := fun i n e => e.1 i n
  X_meas := fun i n => (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_fst)
  X_init := fun i w => by
    have h : (fun e : Env => e.1 i 0) = (fun x : Fin 2 → ℕ → Bool => x i 0) ∘ Prod.fst := rfl
    have hm : Measurable fun x : Fin 2 → ℕ → Bool => x i 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply i)
    rw [h, ← Measure.map_map hm measurable_fst, law, ← Measure.fst, Measure.fst_prod,
      Measure.map_dirac' hm]
    rfl
  X_markov := fun i w n _ => by
    have hm1 : Measurable fun x : Fin 2 → ℕ → Bool => fun k : Fin (n + 1) => x i k :=
      measurable_pi_iff.mpr fun k => (measurable_pi_apply _).comp (measurable_pi_apply i)
    have hm2 : Measurable fun x : Fin 2 → ℕ → Bool => x i (n + 1) :=
      (measurable_pi_apply _).comp (measurable_pi_apply i)
    have h1 : (fun e : Env => ((fun k : Fin (n + 1) => e.1 i k), e.1 i (n + 1)))
        = (fun x : Fin 2 → ℕ → Bool => ((fun k : Fin (n + 1) => x i k), x i (n + 1)))
          ∘ Prod.fst := rfl
    have h2 : (fun e : Env => fun k : Fin (n + 1) => e.1 i k)
        = (fun x : Fin 2 → ℕ → Bool => fun k : Fin (n + 1) => x i k) ∘ Prod.fst := rfl
    rw [h1, h2, ← Measure.map_map (hm1.prodMk hm2) measurable_fst,
      ← Measure.map_map hm1 measurable_fst, law, ← Measure.fst, Measure.fst_prod,
      Measure.map_dirac' (hm1.prodMk hm2), Measure.map_dirac' hm1]
    have hk : (Q.P i n (Markov.col w n)).comap
        (fun x : Fin (n + 1) → Bool => x (Fin.last n)) (measurable_pi_apply _)
        = Kernel.const _ (Measure.dirac (Markov.col w n i)) := by ext x; rfl
    rw [hk, Measure.compProd_const, Measure.dirac_prod_dirac]
    rfl
  X_indep := fun i i' w _ => by
    have hEq : ∀ j : Fin 2, (fun (e : Env) (n : Fin (W.S.T + 1)) => e.1 j n)
        =ᵐ[law w] fun _ n => path w j n := by
      intro j
      have h1 : ∀ᵐ x ∂(Measure.dirac (path w)), x = path w := by
        rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr rfl
      have h2 : ∀ᵐ e ∂law w, e.1 = path w :=
        (Measure.quasiMeasurePreserving_fst (μ := Measure.dirac (path w)) (ν := coin)).ae h1
      filter_upwards [h2] with e he
      rw [he]
    exact ((indepFun_const_left _ _)).congr (hEq i).symm (hEq i').symm
  ε := noise
  ε_meas := noise_meas
  ε_memLp := fun i t w => .of_bound (noise_meas i t).aestronglyMeasurable 1
    (.of_forall fun e => by rw [Real.norm_eq_abs]; exact abs_noise_le i t e)
  ε_mean := fun i t w => by
    have h : noise i t = fun e : Env =>
        (fun b : Bool => if i = 0 ∧ t.val = 0 then (if b then (1 : ℝ) else -1) else 0) e.2 := rfl
    rw [h]
    filter_upwards [condExp_sign w fun b : Bool =>
      if i = 0 ∧ t.val = 0 then (if b then (1 : ℝ) else -1) else 0] with e he
    refine he.trans ?_
    simp only [ite_true, Bool.false_eq_true, ite_false, Pi.zero_apply]
    split_ifs <;> norm_num
  ε_cross := fun i t i' t' w hne => by
    have h : noise i t * noise i' t' = 0 := by
      funext e
      simp only [Pi.mul_apply, Pi.zero_apply, noise]
      by_cases h1 : i = 0 ∧ t.val = 0
      · by_cases h2 : i' = 0 ∧ t'.val = 0
        · exact absurd (Prod.ext (h1.1.trans h2.1.symm) (Fin.ext (h1.2.trans h2.2.symm))) hne
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [h, condExp_zero]
  ε_sq := fun i t w => by
    have h : noise i t ^ 2 = fun e : Env =>
        (fun b : Bool => (if i = 0 ∧ t.val = 0 then (if b then (1 : ℝ) else -1) else 0) ^ 2)
          e.2 := rfl
    rw [h]
    filter_upwards [condExp_sign w fun b : Bool =>
      (if i = 0 ∧ t.val = 0 then (if b then (1 : ℝ) else -1) else 0) ^ 2] with e he
    refine he.le.trans ?_
    split_ifs <;> norm_num

/-- [The printed variance bound applies to the witness](goal), with `t_mix = 1`. -/
theorem var (r : ℕ) (hr : 1 ≤ r) :
    Var[R.model.est r; R.model.joint] ≤ 8 * (1 + 1) * ((r + W.S.ℓ : ℝ) / W.S.T)
      * ((1 / (Fintype.card (Fin 2) : ℝ) ^ 2) * ∑ i, ∑ i',
        (if W.S.Dep i i' then 1 / Real.sqrt (W.S.pmin r i * W.S.pmin r i') else 0)) :=
  R.var_le one_pos (contraction (Real.exp_pos _).le) rfl r (by exact_mod_cast hr)

/-- [The printed MSE bound applies to the witness](goal), with `t_mix = 1`. -/
theorem mse (r : ℕ) (hr : 1 ≤ r) :
    ∫ z, (R.model.est r z - R.model.gate) ^ 2 ∂R.model.joint
      ≤ 4 * Real.exp (-(2 * r) / 1) + 8 * (1 + 1) * ((r + W.S.ℓ : ℝ) / W.S.T)
        * ((1 / (Fintype.card (Fin 2) : ℝ) ^ 2) * ∑ i, ∑ i',
          (if W.S.Dep i i' then 1 / Real.sqrt (W.S.pmin r i * W.S.pmin r i') else 0)) :=
  R.mse_le one_pos (contraction (Real.exp_pos _).le) rfl r (by exact_mod_cast hr)

/-- [The bias bound applies to the witness](goal), with `t_mix = 1`. -/
theorem bias (r : ℕ) :
    |∫ z, R.model.est r z ∂R.model.joint - R.model.gate| ≤ 2 * Real.exp (-(r : ℝ) / 1) :=
  R.bias_le (contraction (Real.exp_pos _).le) r

/-- [The witness has global effect 1](goal), so it is not degenerate. -/
theorem gate_eq : R.model.gate = 1 := by
  have h : ∀ (i : Fin 2) (t : Fin W.S.T) (a : Bool),
      R.model.m i t (fun _ _ => a) = if a then 1 else 0 := by
    intro i t a
    rw [R.model_m]
    unfold StateModel.mean
    have hl : Q.law Q.init i (fun _ _ => a) (t.val + 1) = Measure.dirac a := by
      have := Q.law_prob Q.init_prob i (fun _ _ => a) t.val
      have hc : Markov.col (S := W.S) (fun _ _ => a) t.val i = a := by
        unfold Markov.col; simp
      simp only [StateModel.law]
      change Kernel.const Bool (Measure.dirac (Markov.col (S := W.S) (fun _ _ => a) t.val i)) ∘ₘ _
        = _
      rw [hc, Measure.const_comp, measure_univ, one_smul]
    rw [hl, integral_dirac]
    rfl
  unfold OutcomeModel.gate
  simp only [h]
  simp
  norm_num

end GW
end JiaKallusYu
