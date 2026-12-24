/-
Jia, Kallus & Yu (arXiv:2312.15574v6): outcome models over an arbitrary probability space, and
the transfer of moment bounds from the finite models of `Model.lean`.

* `OutcomeModel S Ω`: for each treatment matrix `w`, a probability measure `κ w` on a measurable
  space `Ω` and square-integrable outcomes. `joint` is the law of the cell assignment and the
  environment, `est`, `hD`, `gate`, `m` and `cc` are the paper's estimator, HT terms, estimand,
  conditional means and conditional covariances.
* `surrogate`: a finite `Model` with the same conditional means and covariances. The covariance
  matrix given `W = w` is `Bᵀ B`; the surrogate draws a row of `B` uniformly (and an idle row)
  and a random sign. The mean and the second moments of a statistic linear in the outcomes
  depend only on the conditional first and second moments, so `integral_est_sub_sq`, `var_est`
  and `cov_hD` say that the two models have the same bias, variance, MSE and covariances. This
  lets the finite proofs carry over without repeating them.
* `indepFun_hD` (Lemma 1): if the outcomes of distinct units are independent given `W` and the
  law of `Y_{it}` given `W = w` depends on `w` only through `nb i`, then the HT terms of units
  with no common cluster are independent.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Printed
public import Causalean.Stat.FiniteDesign.FiniteDesignMeasure
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign)

set_option linter.unusedSectionVars false

namespace JiaKallusYu

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

/-- A [general outcome model](goal) over [a setting](hyp:S): [for each treatment matrix, a
probability measure on the environment space](hyp:κ,prob) and [square-integrable
outcomes](hyp:Y,meas,memLp). -/
structure OutcomeModel (S : Setup U K) (Ω : Type*) [MeasurableSpace Ω] where
  /-- The law of the environment given the treatment matrix. -/
  κ : (U → Fin S.T → Bool) → Measure Ω
  prob : ∀ w, IsProbabilityMeasure (κ w)
  /-- The outcome of each unit-round given the treatment matrix and the environment. -/
  Y : U → Fin S.T → (U → Fin S.T → Bool) → Ω → ℝ
  meas : ∀ i t w, Measurable (Y i t w)
  memLp : ∀ i t w, MemLp (Y i t w) 2 (κ w)

namespace OutcomeModel

variable {S : Setup U K} {Ω : Type*} [MeasurableSpace Ω] (P : OutcomeModel S Ω)

instance (w : U → Fin S.T → Bool) : IsProbabilityMeasure (P.κ w) := P.prob w

/-- The [conditional mean outcome `E[Y_{it} | W = w]`](goal). -/
noncomputable def m (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) : ℝ := ∫ ω, P.Y i t w ω ∂P.κ w

/-- The [conditional covariance `Cov(Y_{it}, Y_{i't'} | W = w)`](goal). -/
noncomputable def cc (i : U) (t : Fin S.T) (i' : U) (t' : Fin S.T) (w : U → Fin S.T → Bool) : ℝ :=
  cov[P.Y i t w, P.Y i' t' w; P.κ w]

/-- The [law of the environment given the cell assignment](goal), as a Markov kernel. -/
noncomputable def kernel : Kernel (K × Fin S.T → Bool) Ω :=
  Kernel.ofFunOfCountable fun A => P.κ (S.treat A)

instance : IsMarkovKernel P.kernel := ⟨fun A => P.prob (S.treat A)⟩

lemma kernel_apply (A : K × Fin S.T → Bool) : P.kernel A = P.κ (S.treat A) := rfl

/-- The [joint law of the cell assignment and the environment](goal): the assignment comes from
the clustered switchback design, then the environment from `κ`. -/
noncomputable def joint : Measure ((K × Fin S.T → Bool) × Ω) := S.design.toMeasure ⊗ₘ P.kernel

instance : IsProbabilityMeasure P.joint := by unfold joint; infer_instance

/-- The [HT term `Δ̂^r_{it}`](goal). -/
noncomputable def hD (r : ℕ) (i : U) (t : Fin S.T) (z : (K × Fin S.T → Bool) × Ω) : ℝ :=
  S.gHT r i t z.1 * P.Y i t (S.treat z.1) z.2

/-- The [radius-`r` truncated Horvitz–Thompson estimator `Δ̂^r`](goal). -/
noncomputable def est (r : ℕ) (z : (K × Fin S.T → Bool) × Ω) : ℝ :=
  (1 / ((Fintype.card U : ℝ) * S.T)) * ∑ i, ∑ t, P.hD r i t z

/-- The [global average treatment effect `Δ`](goal). -/
noncomputable def gate : ℝ :=
  (1 / ((Fintype.card U : ℝ) * S.T)) *
    ∑ i, ∑ t, (P.m i t (fun _ _ => true) - P.m i t (fun _ _ => false))

/-- [Joint integrals average the conditional ones](goal), for [a measurable
function](hyp:hF) that is [integrable given each assignment](hyp:hi). -/
lemma integral_joint {F : (K × Fin S.T → Bool) × Ω → ℝ} (hF : Measurable F)
    (hi : ∀ A, Integrable (fun ω => F (A, ω)) (P.κ (S.treat A))) :
    ∫ z, F z ∂P.joint = S.design.E (fun A => ∫ ω, F (A, ω) ∂P.κ (S.treat A)) := by
  have hint : Integrable F P.joint :=
    (Measure.integrable_compProd_iff hF.aestronglyMeasurable).mpr
      ⟨.of_forall hi, .of_finite⟩
  unfold joint at hint ⊢
  rw [Measure.integral_compProd hint, FiniteDesign.integral_toMeasure]
  rfl

lemma integrable_joint {F : (K × Fin S.T → Bool) × Ω → ℝ} (hF : Measurable F)
    (hi : ∀ A, Integrable (fun ω => F (A, ω)) (P.κ (S.treat A))) : Integrable F P.joint :=
  (Measure.integrable_compProd_iff hF.aestronglyMeasurable).mpr ⟨.of_forall hi, .of_finite⟩

/-! ### Statistics linear in the outcomes -/

/-- The [statistic `∑_{i,t} G_{it}(A) Y_{it}`](goal) with [weights depending on the
assignment](hyp:G). -/
noncomputable def lin (G : (K × Fin S.T → Bool) → U × Fin S.T → ℝ)
    (z : (K × Fin S.T → Bool) × Ω) : ℝ :=
  ∑ a, G z.1 a * P.Y a.1 a.2 (S.treat z.1) z.2

lemma measurable_lin (G : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) : Measurable (P.lin G) := by
  refine measurable_from_prod_countable_right fun A => ?_
  exact Finset.measurable_sum _ fun a _ => (P.meas a.1 a.2 (S.treat A)).const_mul (G A a)

lemma memLp_lin_cond (G : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) (A : K × Fin S.T → Bool) :
    MemLp (fun ω => P.lin G (A, ω)) 2 (P.κ (S.treat A)) :=
  memLp_finsetSum _ fun a _ => (P.memLp a.1 a.2 (S.treat A)).const_mul (G A a)

lemma memLp_lin (G : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) : MemLp (P.lin G) 2 P.joint := by
  rw [memLp_two_iff_integrable_sq (P.measurable_lin G).aestronglyMeasurable]
  exact P.integrable_joint ((P.measurable_lin G).pow_const 2) fun A =>
    (P.memLp_lin_cond G A).integrable_sq

/-- [`E[∑ G Y] = E_A ∑ G(A) m(W)`](goal). -/
lemma integral_lin (G : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) :
    ∫ z, P.lin G z ∂P.joint
      = S.design.E (fun A => ∑ a, G A a * P.m a.1 a.2 (S.treat A)) := by
  rw [P.integral_joint (P.measurable_lin G) fun A =>
    (P.memLp_lin_cond G A).integrable one_le_two]
  refine FiniteDesign.E_congr _ fun A => ?_
  unfold lin m
  rw [integral_finsetSum _ fun a _ =>
    ((P.memLp a.1 a.2 (S.treat A)).integrable one_le_two).const_mul (G A a)]
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _

lemma cc_add (i : U) (t : Fin S.T) (i' : U) (t' : Fin S.T) (w : U → Fin S.T → Bool) :
    ∫ ω, P.Y i t w ω * P.Y i' t' w ω ∂P.κ w = P.cc i t i' t' w + P.m i t w * P.m i' t' w := by
  unfold cc m
  rw [covariance_eq_sub (P.memLp i t w) (P.memLp i' t' w)]
  simp only [Pi.mul_apply]
  ring

/-- [`E[(∑ G Y)(∑ H Y)] = E_A ∑∑ G H (cc + m m')`](goal). -/
lemma integral_lin_mul (G H : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) :
    ∫ z, P.lin G z * P.lin H z ∂P.joint
      = S.design.E (fun A => ∑ a, ∑ b, G A a * H A b
          * (P.cc a.1 a.2 b.1 b.2 (S.treat A)
            + P.m a.1 a.2 (S.treat A) * P.m b.1 b.2 (S.treat A))) := by
  rw [P.integral_joint (F := fun z => P.lin G z * P.lin H z)
    ((P.measurable_lin G).mul (P.measurable_lin H)) fun A =>
    (P.memLp_lin_cond G A).integrable_mul (P.memLp_lin_cond H A)]
  refine FiniteDesign.E_congr _ fun A => ?_
  have hab : ∀ a b : U × Fin S.T, Integrable (fun ω => G A a * H A b
      * (P.Y a.1 a.2 (S.treat A) ω * P.Y b.1 b.2 (S.treat A) ω)) (P.κ (S.treat A)) :=
    fun a b => ((P.memLp a.1 a.2 _).integrable_mul (P.memLp b.1 b.2 _)).const_mul _
  have e : (fun ω => P.lin G (A, ω) * P.lin H (A, ω)) = fun ω => ∑ a, ∑ b, G A a * H A b
      * (P.Y a.1 a.2 (S.treat A) ω * P.Y b.1 b.2 (S.treat A) ω) := by
    funext ω
    unfold lin
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hab a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hab a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, P.cc_add]

end OutcomeModel

namespace Model

variable {S : Setup U K} {Ω : Type*} [Fintype Ω] (M : Model S Ω)

/-- The [statistic `∑_{i,t} G_{it}(A) Y_{it}`](goal) of a finite model. -/
noncomputable def lin (G : (K × Fin S.T → Bool) → U × Fin S.T → ℝ)
    (z : (K × Fin S.T → Bool) × Ω) : ℝ :=
  ∑ a, G z.1 a * M.Y a.1 a.2 (S.treat z.1) z.2

lemma E_lin (G : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) :
    M.joint.E (M.lin G) = S.design.E (fun A => ∑ a, G A a * M.m a.1 a.2 (S.treat A)) := by
  rw [M.E_joint]
  refine FiniteDesign.E_congr _ fun A => ?_
  unfold lin m
  rw [FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun a _ =>
    FiniteDesign.E_const_mul (M.κ (S.treat A)) (G A a) (M.Y a.1 a.2 (S.treat A))

lemma E_lin_mul (G H : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) :
    M.joint.E (fun z => M.lin G z * M.lin H z)
      = S.design.E (fun A => ∑ a, ∑ b, G A a * H A b
          * (M.cc a.1 a.2 b.1 b.2 (S.treat A)
            + M.m a.1 a.2 (S.treat A) * M.m b.1 b.2 (S.treat A))) := by
  rw [M.E_joint]
  refine FiniteDesign.E_congr _ fun A => ?_
  have e : ∀ ω, M.lin G (A, ω) * M.lin H (A, ω) = ∑ a, ∑ b, G A a * H A b
      * (M.Y a.1 a.2 (S.treat A) ω * M.Y b.1 b.2 (S.treat A) ω) := by
    intro ω
    unfold lin
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [FiniteDesign.E_congr _ e, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [FiniteDesign.E_const_mul, cc, FiniteDesign.Cov_eq, m, m]
  ring

end Model

namespace OutcomeModel

variable {S : Setup U K} {Ω : Type*} [MeasurableSpace Ω] (P : OutcomeModel S Ω)

/-! ### The finite surrogate -/

/-- The [conditional covariance matrix of all outcomes given `W = w`](goal). -/
noncomputable def covMat (w : U → Fin S.T → Bool) : Matrix (U × Fin S.T) (U × Fin S.T) ℝ :=
  Matrix.of fun a b => P.cc a.1 a.2 b.1 b.2 w

lemma covMat_posSemidef (w : U → Fin S.T → Bool) : (P.covMat w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp [covMat, cc, covariance_comm]
  · have h : star x ⬝ᵥ (P.covMat w).mulVec x
        = Var[∑ a, x a • P.Y a.1 a.2 w; P.κ w] := by
      rw [variance_sum fun a => (P.memLp a.1 a.2 w).const_smul (x a)]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, covMat, cc, Matrix.of_apply,
        covariance_smul_left, covariance_smul_right, star_trivial, Pi.star_apply]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h]
    exact variance_nonneg _ _

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma exists_factor (w : U → Fin S.T → Bool) :
    ∃ B : Matrix (U × Fin S.T) (U × Fin S.T) ℝ, ∀ a b, P.cc a.1 a.2 b.1 b.2 w
      = ∑ k, B k a * B k b := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (P.covMat_posSemidef w).nonneg
  refine ⟨B, fun a b => ?_⟩
  have := congrFun (congrFun hB a) b
  simpa [covMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose] using this

/-- A [square root `B` of the conditional covariance matrix](goal): `Σ_w = Bᵀ B`. -/
noncomputable def factor (w : U → Fin S.T → Bool) : Matrix (U × Fin S.T) (U × Fin S.T) ℝ :=
  (P.exists_factor w).choose

lemma factor_spec (w : U → Fin S.T → Bool) (a b : U × Fin S.T) :
    P.cc a.1 a.2 b.1 b.2 w = ∑ k, P.factor w k a * P.factor w k b :=
  (P.exists_factor w).choose_spec a b

/-- The [centred outcomes of the surrogate](goal): a uniformly drawn row of the factor (or none),
with a random sign, scaled by the root of the number of rows. -/
noncomputable def dev (w : U → Fin S.T → Bool) (a : U × Fin S.T)
    (x : Option (U × Fin S.T) × Bool) : ℝ :=
  (if x.2 then 1 else -1) * (Real.sqrt (Fintype.card (U × Fin S.T) + 1)
    * x.1.elim 0 (fun k => P.factor w k a))

/-- The [finite surrogate of a general outcome model](goal): the same conditional means and
covariances, on a finite environment. -/
noncomputable def surrogate : Model S (Option (U × Fin S.T) × Bool) where
  κ := fun _ => uniformDesign _
  Y := fun i t w x => P.m i t w + P.dev w (i, t) x

lemma E_dev (w : U → Fin S.T → Bool) (a : U × Fin S.T) :
    (uniformDesign (Option (U × Fin S.T) × Bool)).E (P.dev w a) = 0 := by
  rw [E_uniformDesign, Fintype.sum_prod_type]
  simp [dev]

lemma E_dev_mul (w : U → Fin S.T → Bool) (a b : U × Fin S.T) :
    (uniformDesign (Option (U × Fin S.T) × Bool)).E (fun x => P.dev w a x * P.dev w b x)
      = P.cc a.1 a.2 b.1 b.2 w := by
  rw [E_uniformDesign, Fintype.sum_prod_type, P.factor_spec, Fintype.sum_option]
  set c : ℝ := Fintype.card (U × Fin S.T) + 1 with hc
  have hc0 : 0 < c := by positivity
  have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have h1 : ∀ k : U × Fin S.T, ∑ s : Bool, P.dev w a (some k, s) * P.dev w b (some k, s)
      = 2 * c * (P.factor w k a * P.factor w k b) := by
    intro k
    simp only [Fintype.sum_bool, dev, Option.elim, ← hc]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    linear_combination 2 * (P.factor w k a * P.factor w k b) * hs
  have h0 : ∑ s : Bool, P.dev w a (none, s) * P.dev w b (none, s) = 0 := by simp [dev]
  rw [h0, zero_add, Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum, ← mul_assoc]
  have hcard : (Fintype.card (Option (U × Fin S.T) × Bool) : ℝ) = 2 * c := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, hc]; push_cast; ring
  rw [hcard, one_div_mul_cancel (by positivity), one_mul]

@[simp] lemma surrogate_m (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    P.surrogate.m i t w = P.m i t w := by
  unfold Model.m surrogate
  rw [FiniteDesign.E_add, FiniteDesign.E_const, E_dev, add_zero]

@[simp] lemma surrogate_cc (i : U) (t : Fin S.T) (i' : U) (t' : Fin S.T)
    (w : U → Fin S.T → Bool) : P.surrogate.cc i t i' t' w = P.cc i t i' t' w := by
  rw [← P.E_dev_mul w (i, t) (i', t')]
  have h1 := P.surrogate_m i t w
  have h2 := P.surrogate_m i' t' w
  unfold Model.m at h1 h2
  unfold Model.cc FiniteDesign.Cov
  rw [h1, h2]
  exact FiniteDesign.E_congr _ fun x => by simp [surrogate]

/-- [The surrogate has the same conditional second moments](goal). -/
lemma surrogate_sq (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    (P.surrogate.κ w).E (fun x => P.surrogate.Y i t w x ^ 2) = ∫ ω, P.Y i t w ω ^ 2 ∂P.κ w := by
  have h := P.surrogate_cc i t i t w
  have hm := P.surrogate_m i t w
  unfold Model.m at hm
  unfold Model.cc at h
  rw [FiniteDesign.Cov_eq, hm] at h
  have h2 := P.cc_add i t i t w
  simp only [pow_two]
  linarith

@[simp] lemma surrogate_gate : P.surrogate.gate = P.gate := by
  simp [Model.gate, gate]

lemma integral_lin_eq (G : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) :
    ∫ z, P.lin G z ∂P.joint = P.surrogate.joint.E (P.surrogate.lin G) := by
  rw [P.integral_lin, Model.E_lin]
  simp only [surrogate_m]

lemma integral_lin_mul_eq (G H : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) :
    ∫ z, P.lin G z * P.lin H z ∂P.joint
      = P.surrogate.joint.E (fun z => P.surrogate.lin G z * P.surrogate.lin H z) := by
  rw [P.integral_lin_mul, Model.E_lin_mul]
  simp only [surrogate_m, surrogate_cc]

/-- [Covariances of linear statistics agree with the surrogate's](goal). -/
lemma cov_lin (G H : (K × Fin S.T → Bool) → U × Fin S.T → ℝ) :
    cov[P.lin G, P.lin H; P.joint]
      = P.surrogate.joint.Cov (P.surrogate.lin G) (P.surrogate.lin H) := by
  rw [covariance_eq_sub (P.memLp_lin G) (P.memLp_lin H), FiniteDesign.Cov_eq,
    ← P.integral_lin_eq, ← P.integral_lin_eq, ← P.integral_lin_mul_eq]
  rfl

/-- The [weights of the estimator](goal). -/
noncomputable def estW (S : Setup U K) (r : ℕ) (A : K × Fin S.T → Bool) (a : U × Fin S.T) : ℝ :=
  1 / ((Fintype.card U : ℝ) * S.T) * S.gHT r a.1 a.2 A

/-- The [weights of the HT term of `(i, t)`](goal). -/
noncomputable def hDW (S : Setup U K) (r : ℕ) (i : U) (t : Fin S.T) (A : K × Fin S.T → Bool)
    (a : U × Fin S.T) : ℝ :=
  if a = (i, t) then S.gHT r i t A else 0

lemma est_eq_lin (r : ℕ) : P.est r = P.lin (estW S r) := by
  funext z
  simp only [est, hD, lin, estW, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

lemma surrogate_est_eq_lin (r : ℕ) : P.surrogate.est r = P.surrogate.lin (estW S r) := by
  funext z
  simp only [Model.est, Model.hD, Model.lin, estW, Fintype.sum_prod_type, Finset.mul_sum,
    mul_assoc]

lemma hD_eq_lin (r : ℕ) (i : U) (t : Fin S.T) : P.hD r i t = P.lin (hDW S r i t) := by
  funext z
  simp [hD, lin, hDW, ite_mul]

lemma surrogate_hD_eq_lin (r : ℕ) (i : U) (t : Fin S.T) :
    P.surrogate.hD r i t = P.surrogate.lin (hDW S r i t) := by
  funext z
  simp [Model.hD, Model.lin, hDW, ite_mul]

/-- [The estimator has the same mean as in the surrogate](goal). -/
theorem integral_est (r : ℕ) :
    ∫ z, P.est r z ∂P.joint = P.surrogate.joint.E (P.surrogate.est r) := by
  rw [est_eq_lin, surrogate_est_eq_lin, integral_lin_eq]

/-- [The estimator has the same variance as in the surrogate](goal). -/
theorem var_est (r : ℕ) : Var[P.est r; P.joint] = P.surrogate.joint.Var (P.surrogate.est r) := by
  rw [est_eq_lin, surrogate_est_eq_lin,
    ← covariance_self (P.measurable_lin _).aemeasurable, cov_lin, FiniteDesign.Cov_self]

/-- [HT terms have the same covariances as in the surrogate](goal). -/
theorem cov_hD (r : ℕ) (i : U) (t : Fin S.T) (i' : U) (t' : Fin S.T) :
    cov[P.hD r i t, P.hD r i' t'; P.joint]
      = P.surrogate.joint.Cov (P.surrogate.hD r i t) (P.surrogate.hD r i' t') := by
  rw [hD_eq_lin, hD_eq_lin, surrogate_hD_eq_lin, surrogate_hD_eq_lin, cov_lin]

lemma memLp_est (r : ℕ) : MemLp (P.est r) 2 P.joint := by
  rw [est_eq_lin]; exact P.memLp_lin _

/-- [`E[(Δ̂^r − c)²] = Var Δ̂^r + (E Δ̂^r − c)²`](goal). -/
lemma integral_est_sub_sq (r : ℕ) (c : ℝ) :
    ∫ z, (P.est r z - c) ^ 2 ∂P.joint
      = P.surrogate.joint.E (fun z => (P.surrogate.est r z - c) ^ 2) := by
  have hX := P.memLp_est r
  have h1 : ∫ z, (P.est r z - c) ^ 2 ∂P.joint
      = Var[P.est r; P.joint] + (∫ z, P.est r z ∂P.joint - c) ^ 2 := by
    have e : ∀ z, (P.est r z - c) ^ 2 = P.est r z ^ 2 - 2 * c * P.est r z + c ^ 2 :=
      fun z => by ring
    have i1 : Integrable (fun z => P.est r z ^ 2) P.joint := hX.integrable_sq
    have i2 : Integrable (fun z => 2 * c * P.est r z) P.joint :=
      (hX.integrable one_le_two).const_mul _
    have i3 : Integrable (fun z => P.est r z ^ 2 - 2 * c * P.est r z) P.joint := i1.sub i2
    simp only [e]
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
      integral_const, variance_eq_sub hX]
    simp only [probReal_univ, one_smul, Pi.pow_apply]
    ring
  rw [h1, E_sq_sub_eq, var_est, integral_est]

/-! ### Independence of far-apart units (Lemma 1) -/

open ExperimentLib.Statistics.DesignBased (ReadsOnly) in
/-- **Lemma 1 (independence for far-apart individuals).** If [outcomes of distinct units are
independent given `W`](hyp:hind) and [the law of `Y_{it}` given `W = w` depends on `w` only
through the neighbourhood of `i`](hyp:hloc), then [the HT terms of two units with no common
cluster are independent](goal). -/
theorem indepFun_hD
    (hind : ∀ i t i' t' w, i ≠ i' → IndepFun (P.Y i t w) (P.Y i' t' w) (P.κ w))
    (hloc : ∀ i t w w', (∀ j ∈ S.nb i, ∀ s, w j s = w' j s) →
      (P.κ w).map (P.Y i t w) = (P.κ w').map (P.Y i t w'))
    (r : ℕ) {i i' : U} (hd : ¬ S.Dep i i') (t t' : Fin S.T) :
    IndepFun (P.hD r i t) (P.hD r i' t') P.joint := by
  have hmeas : ∀ i t, Measurable (P.hD r i t) := fun i t => by
    rw [hD_eq_lin]; exact P.measurable_lin _
  have hne := S.ne_of_not_dep hd
  have hdisj : Disjoint (S.nbCells i) (S.nbCells i') := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Setup.nbCells, mem_filter, mem_univ, true_and] at h1 h2
    exact (Finset.disjoint_left.mp (not_not.mp hd)) h1 h2
  -- the conditional probability that `Δ̂_{it}` falls in `s`, given the assignment
  let F : U → Fin S.T → Set ℝ → (K × Fin S.T → Bool) → ℝ := fun i t s A =>
    (P.κ (S.treat A)).real ((fun y => S.gHT r i t A * y) ∘ P.Y i t (S.treat A) ⁻¹' s)
  have hF : ∀ i t s, MeasurableSet s →
      ReadsOnly (α := fun _ : K × Fin S.T => Bool) (S.nbCells i) (F i t s) := by
    intro i t s hs A A' h
    have hg : S.gHT r i t A = S.gHT r i t A' :=
      ((S.readsOnly_gHT r i t).mono (S.cells_subset_nbCells r i t)) A A' h
    have hY : (P.κ (S.treat A)).map (P.Y i t (S.treat A))
        = (P.κ (S.treat A')).map (P.Y i t (S.treat A')) := by
      refine hloc i t _ _ fun j hj s => ?_
      exact h _ (by simp [Setup.nbCells]; exact ⟨j, hj, rfl⟩)
    have hs' : MeasurableSet ((fun y : ℝ => S.gHT r i t A' * y) ⁻¹' s) :=
      (measurable_const_mul _) hs
    simp only [F, hg, Set.preimage_comp, measureReal_def]
    rw [← Measure.map_apply (P.meas i t _) hs', ← Measure.map_apply (P.meas i t _) hs', hY]
  have hjoint : ∀ E : Set ((K × Fin S.T → Bool) × Ω), MeasurableSet E →
      P.joint.real E = S.design.E (fun A => (P.κ (S.treat A)).real (Prod.mk A ⁻¹' E)) := by
    intro E hE
    have h := P.integral_joint (F := E.indicator 1) (measurable_one.indicator hE)
      (fun A => (integrable_const (1 : ℝ)).indicator (measurable_prodMk_left hE))
    rw [integral_indicator_one hE] at h
    rw [h]
    exact FiniteDesign.E_congr _ fun A =>
      integral_indicator_one (measurable_prodMk_left (x := A) hE)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s s' hs hs'
  have key : P.joint.real (P.hD r i t ⁻¹' s ∩ P.hD r i' t' ⁻¹' s')
      = P.joint.real (P.hD r i t ⁻¹' s) * P.joint.real (P.hD r i' t' ⁻¹' s') := by
    rw [hjoint _ ((hmeas i t hs).inter (hmeas i' t' hs')), hjoint _ (hmeas i t hs),
      hjoint _ (hmeas i' t' hs')]
    refine Eq.trans ?_ (S.E_mul_disj hdisj (hF i t s hs) (hF i' t' s' hs'))
    refine FiniteDesign.E_congr _ fun A => ?_
    have h := ((hind i t i' t' (S.treat A) hne).comp
      (measurable_const_mul (S.gHT r i t A)) (measurable_const_mul (S.gHT r i' t' A)))
    have h2 := (indepFun_iff_measure_inter_preimage_eq_mul.mp h) s s' hs hs'
    simp only [F, measureReal_def]
    rw [← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal h2
  have := congrArg ENNReal.ofReal key
  rwa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal,
    ofReal_measureReal] at this

end OutcomeModel

end JiaKallusYu
