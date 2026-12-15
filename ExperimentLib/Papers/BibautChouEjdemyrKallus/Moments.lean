/-
Exact moments for Bibaut, Chou, Ejdemyr & Kallus, "Learning the covariance of treatment effects
across many weak experiments" (arXiv:2402.17637v2), Section 4.

The paper's data are `K` experiments of `n = 2m` units each, `m` per arm, assigned completely at
random. Conditional on the assignment the units are independent (§2.1). We work conditionally on
the assignment, so a unit is a cell label `(t, a, j) : Fin K × Bool × Fin m` (experiment, arm,
index within the arm). Every covariance matrix in the paper is handled one entry `(g, h)` at a
time: `X` is metric `g` and `Y` is metric `h` of `D = [Y, S]`.

* `UnitModel`: square-integrable `X`, `Y`, uncorrelated across distinct units
  (`UnitModel.ofIndep` builds one from pairwise independence).
* `integral_lin_mul_lin`: the master identity
  `E[(∑ aᵤXᵤ)(∑ bᵥYᵥ)] = (∑ aᵤ E Xᵤ)(∑ bᵥ E Yᵥ) + ∑ aᵤbᵤ Cov(Xᵤ, Yᵤ)`.
* `integral_lin_mul_lin_disjoint`: two linear statistics built from disjoint sets of units
  (folds) satisfy `E[AB] = E[A] E[B]`; this is why a split-sample product is unbiased.
* `integral_offDiag`: `E[∑_{u ≠ v} aᵤbᵥXᵤYᵥ] = ∑_{u ≠ v} aᵤbᵥ E Xᵤ E Yᵥ`.
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace BibautChouEjdemyrKallus

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- [Unit-level data for one entry `(g, h)`](goal): metric `g` is `X u` and metric `h` is `Y u`,
[both square-integrable](hyp:memX,memY) and [uncorrelated across distinct units](hyp:uncorr), as
they are when units are independent given the assignment (§2.1). -/
structure UnitModel (P : Measure Ω) (U : Type*) where
  /-- Metric `g` of unit `u`. -/
  X : U → Ω → ℝ
  /-- Metric `h` of unit `u`. -/
  Y : U → Ω → ℝ
  memX : ∀ u, MemLp (X u) 2 P
  memY : ∀ u, MemLp (Y u) 2 P
  uncorr : ∀ u v, u ≠ v → ∫ ω, X u ω * Y v ω ∂P = (∫ ω, X u ω ∂P) * ∫ ω, Y v ω ∂P

namespace UnitModel

variable {U : Type*}

/-- [A `UnitModel` from pairwise independence](goal): if [`Xᵤ` and `Yᵥ` are independent for
`u ≠ v`](hyp:hind), they are uncorrelated. -/
noncomputable def ofIndep (X Y : U → Ω → ℝ) (memX : ∀ u, MemLp (X u) 2 P)
    (memY : ∀ u, MemLp (Y u) 2 P) (hind : ∀ u v, u ≠ v → IndepFun (X u) (Y v) P) :
    UnitModel P U where
  X := X
  Y := Y
  memX := memX
  memY := memY
  uncorr u v huv :=
    (hind u v huv).integral_fun_mul_eq_mul_integral (memX u).aestronglyMeasurable
      (memY v).aestronglyMeasurable

/-- The mean of `X u`. -/
noncomputable def mX (M : UnitModel P U) (u : U) : ℝ := ∫ ω, M.X u ω ∂P
/-- The mean of `Y u`. -/
noncomputable def mY (M : UnitModel P U) (u : U) : ℝ := ∫ ω, M.Y u ω ∂P
/-- The unit-level covariance `Cov(X u, Y u)`. -/
noncomputable def cXY (M : UnitModel P U) (u : U) : ℝ :=
  ∫ ω, M.X u ω * M.Y u ω ∂P - M.mX u * M.mY u

lemma integrable_mul (M : UnitModel P U) (u v : U) :
    Integrable (fun ω => M.X u ω * M.Y v ω) P :=
  (M.memX u).integrable_mul (M.memY v)

lemma integral_mul (M : UnitModel P U) [DecidableEq U] (u v : U) :
    ∫ ω, M.X u ω * M.Y v ω ∂P = M.mX u * M.mY v + if u = v then M.cXY u else 0 := by
  by_cases h : u = v
  · subst h; simp [cXY]
  · simp [h, M.uncorr u v h, mX, mY]

variable [Fintype U] [DecidableEq U]

/-- **Master identity.** [`E[(∑ aᵤXᵤ)(∑ bᵥYᵥ)] = (∑ aᵤ E Xᵤ)(∑ bᵥ E Yᵥ) + ∑ aᵤbᵤ Cov(Xᵤ, Yᵤ)`](goal)
for any weights. -/
theorem integral_lin_mul_lin (M : UnitModel P U) (a b : U → ℝ) :
    ∫ ω, (∑ u, a u * M.X u ω) * (∑ v, b v * M.Y v ω) ∂P
      = (∑ u, a u * M.mX u) * (∑ v, b v * M.mY v) + ∑ u, a u * b u * M.cXY u := by
  have hexp : ∀ ω, (∑ u, a u * M.X u ω) * (∑ v, b v * M.Y v ω)
      = ∑ u, ∑ v, a u * b v * (M.X u ω * M.Y v ω) := by
    intro ω; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
    (M.integrable_mul u v).const_mul _]
  simp_rw [integral_finsetSum _ fun v _ => (M.integrable_mul _ v).const_mul _,
    integral_const_mul, M.integral_mul]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_; ring

/-- **Split-sample products are unbiased.** If [the two weight vectors have disjoint
supports](hyp:hdisj) (the statistics use disjoint folds of units), then
[`E[(∑ aᵤXᵤ)(∑ bᵥYᵥ)] = E[∑ aᵤXᵤ] E[∑ bᵥYᵥ]`](goal) with no covariance term. -/
theorem integral_lin_mul_lin_disjoint (M : UnitModel P U) (a b : U → ℝ)
    (hdisj : ∀ u, a u * b u = 0) :
    ∫ ω, (∑ u, a u * M.X u ω) * (∑ v, b v * M.Y v ω) ∂P
      = (∑ u, a u * M.mX u) * (∑ v, b v * M.mY v) := by
  rw [integral_lin_mul_lin]; simp [hdisj]

/-- **Off-diagonal sums.** [`E[∑_{u ≠ v} aᵤbᵥXᵤYᵥ] = ∑_{u ≠ v} aᵤbᵥ E Xᵤ E Yᵥ`](goal): the
leave-one-out (jackknife) sums see no unit-level covariance. -/
theorem integral_offDiag (M : UnitModel P U) (a b : U → ℝ) :
    ∫ ω, ∑ u, ∑ v ∈ univ.erase u, a u * b v * (M.X u ω * M.Y v ω) ∂P
      = ∑ u, ∑ v ∈ univ.erase u, a u * b v * (M.mX u * M.mY v) := by
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
    (M.integrable_mul u v).const_mul _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun v _ => (M.integrable_mul u v).const_mul _]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [integral_const_mul, M.uncorr u v (Finset.ne_of_mem_erase hv).symm]; rfl

/-- The same with the roles swapped: [`E[∑_{u ≠ v} aᵤbᵥXᵥYᵤ] = ∑_{u ≠ v} aᵤbᵥ E Xᵥ E Yᵤ`](goal). -/
theorem integral_offDiag' (M : UnitModel P U) (a b : U → ℝ) :
    ∫ ω, ∑ u, ∑ v ∈ univ.erase u, a u * b v * (M.X v ω * M.Y u ω) ∂P
      = ∑ u, ∑ v ∈ univ.erase u, a u * b v * (M.mX v * M.mY u) := by
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
    (M.integrable_mul v u).const_mul _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun v _ => (M.integrable_mul v u).const_mul _]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [integral_const_mul, M.uncorr v u (Finset.ne_of_mem_erase hv)]; rfl

omit [Fintype U] [DecidableEq U] in
/-- A linear statistic of square-integrable variables is square-integrable. -/
lemma memLp_linX (M : UnitModel P U) (s : Finset U) (a : U → ℝ) :
    MemLp (fun ω => ∑ u ∈ s, a u * M.X u ω) 2 P :=
  memLp_finsetSum s fun u _ => (M.memX u).const_mul (a u)

omit [Fintype U] [DecidableEq U] in
/-- A linear statistic of square-integrable variables is square-integrable. -/
lemma memLp_linY (M : UnitModel P U) (s : Finset U) (a : U → ℝ) :
    MemLp (fun ω => ∑ u ∈ s, a u * M.Y u ω) 2 P :=
  memLp_finsetSum s fun u _ => (M.memY u).const_mul (a u)

omit [Fintype U] [DecidableEq U] in
lemma integrable_lin_mul_lin (M : UnitModel P U) (s s' : Finset U) (a b : U → ℝ) :
    Integrable (fun ω => (∑ u ∈ s, a u * M.X u ω) * (∑ v ∈ s', b v * M.Y v ω)) P :=
  (M.memLp_linX s a).integrable_mul (M.memLp_linY s' b)

omit [DecidableEq U] in
/-- [Restricting a model along an injective map](goal) keeps it a model. -/
def comap {V : Type*} (M : UnitModel P U) (f : V → U) (hf : Function.Injective f) :
    UnitModel P V where
  X v := M.X (f v)
  Y v := M.Y (f v)
  memX v := M.memX (f v)
  memY v := M.memY (f v)
  uncorr _ _ h := M.uncorr _ _ (hf.ne h)

end UnitModel

end BibautChouEjdemyrKallus
end ExperimentLib
