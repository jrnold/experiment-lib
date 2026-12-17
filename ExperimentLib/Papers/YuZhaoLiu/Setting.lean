module

public import ExperimentLib.Core.Model.NeighborhoodInterference
public import ExperimentLib.Statistics.DesignBased.Locality
public import ExperimentLib.Statistics.DesignBased.Designs

/-!
# The setting of Yu, Zhao, and Liu's neighborhood-excluded cross-fitting

Yu, Zhao, and Liu (2026), "Unbiased Treatment Effect Estimation under Network Interference via
Neighborhood-Excluded Cross-Fitting", arXiv:2609.23284v1, Section 2.

A finite population `U` sits on a directed network given by in-neighborhoods `g.N i` (the
paper's `N_{i,in}`, `A_ij = 1` iff `j ∈ g.N i`). The assignment `Z ∈ {0,1}^U` has an arbitrary
law `D` (a `FiniteDesign`); a sample split is a fold label `s : U → Fin K`, drawn from a law `Q`
independent of `Z`, so expectations over both are `Q.E (fun s => D.E (F s))`.

## Main definitions

* `assignNbhd` (`M_i`), `outNbhd` (`N_{i,out}`), `secondNbhd` (`Ñ_i`), `nbhdUnion` (`M_T`),
  `adj` (`A_ij`), `adj2` (`Ã_ij`).
* `Estimand`, `wSet` (`O_{*,i}`), `fold` (`I_k`), `foldSet` (`O_{*,I_k}`).
* `omega` (the Horvitz–Thompson weights of eq. (2)), `condE`, `tau` (the three estimands),
  `htEst`.
* `UsesTrainingData`, `adjEst` (the cross-fitted estimator `τ̂*^adj`), `jointE`.
* `IndepBlocks`, `Positivity`, `Assumption2`: Assumption 2.
* `unitSplit` (Definition 1), `clusterSplit` (Definition 2).
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.YuZhaoLiu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The network -/

section Network

variable (g : InNbhd U)

/-- The [assignment neighborhood](goal) `M_i = {i} ∪ N_{i,in}` of [a unit](hyp:i). -/
def assignNbhd (i : U) : Finset U := insert i (g.N i)

/-- The [out-neighbors](goal) `N_{i,out} = {j : A_ji = 1}` of [a unit](hyp:i). -/
def outNbhd (i : U) : Finset U := univ.filter (fun j => i ∈ g.N j)

/-- The [second-order neighborhood](goal) `Ñ_i = {j ≠ i : M_i ∩ M_j ≠ ∅}` of [a unit](hyp:i). -/
def secondNbhd (i : U) : Finset U :=
  univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (assignNbhd g i) (assignNbhd g j))

/-- The [units whose assignments may affect the outcomes of a set](goal) `M_T = ⋃_{i ∈ T} M_i`
of [units](hyp:T). -/
def nbhdUnion (T : Finset U) : Finset U := T.biUnion (assignNbhd g)

/-- The [adjacency matrix](goal) `A_ij = 1(j ∈ N_{i,in})`. -/
def adj (i j : U) : ℝ := if j ∈ g.N i then 1 else 0

/-- The [second-order adjacency matrix](goal) `Ã_ij = 1(j ∈ Ñ_i)`. -/
def adj2 (i j : U) : ℝ := if j ∈ secondNbhd g i then 1 else 0

end Network

/-- The three estimands: direct, indirect, and global. -/
inductive Estimand
  | dir
  | ind
  | gate
  deriving DecidableEq

section Folds

variable (g : InNbhd U) {K : ℕ}

/-- The [units whose assignments determine the weight](goal) `ω_{*,i}`: `O_{dir,i} = {i}`,
`O_{ind,i} = N_{i,in}`, `O_{gate,i} = M_i`. -/
def wSet : Estimand → U → Finset U
  | .dir, i => {i}
  | .ind, i => g.N i
  | .gate, i => assignNbhd g i

/-- [Fold](goal) `I_k` of [a sample split given by fold labels](hyp:s). -/
def fold (s : U → Fin K) (k : Fin K) : Finset U := univ.filter (fun i => s i = k)

/-- [`O_{*,I_k} = ⋃_{i ∈ I_k} O_{*,i}`](goal). -/
def foldSet (est : Estimand) (s : U → Fin K) (k : Fin K) : Finset U :=
  (fold s k).biUnion (wSet g est)

end Folds

/-! ### Weights, estimands, estimators -/

section Design

variable (g : InNbhd U) (D : FiniteDesign (U → Bool))

/-- [`ψ_j = Z_j / P(Z_j = 1) − (1 − Z_j) / P(Z_j = 0)`](goal), the direct-effect weight of
[unit `j`](hyp:j) under [the assignment law](hyp:D). -/
noncomputable def dirTerm (j : U) (z : U → Bool) : ℝ :=
  (if z j then 1 else 0) / D.Pr (fun z => z j = true)
    - (if z j then 0 else 1) / D.Pr (fun z => z j = false)

/-- [All units of a set are treated](goal). -/
def AllTreat (S : Finset U) (z : U → Bool) : Prop := ∀ j ∈ S, z j = true

/-- [All units of a set are in control](goal). -/
def AllCtrl (S : Finset U) (z : U → Bool) : Prop := ∀ j ∈ S, z j = false

instance (S : Finset U) : DecidablePred (AllTreat S) := fun z => by
  unfold AllTreat; infer_instance

instance (S : Finset U) : DecidablePred (AllCtrl S) := fun z => by
  unfold AllCtrl; infer_instance

/-- The [Horvitz–Thompson weights](goal) `ω_{*,i}` of eq. (2). -/
noncomputable def omega : Estimand → U → (U → Bool) → ℝ
  | .dir, i, z => dirTerm D i z
  | .ind, i, z => ∑ j, adj g i j * dirTerm D j z
  | .gate, i, z =>
      FiniteDesign.ind (AllTreat (assignNbhd g i)) z / D.Pr (AllTreat (assignNbhd g i))
        - FiniteDesign.ind (AllCtrl (assignNbhd g i)) z / D.Pr (AllCtrl (assignNbhd g i))

/-- The [conditional expectation](goal) `E(Y | A) = E(Y 1_A) / P(A)` of [a statistic](hyp:Y)
given [an event](hyp:A). -/
noncomputable def condE (Y : (U → Bool) → ℝ) (A : (U → Bool) → Prop) [DecidablePred A] : ℝ :=
  D.E (fun z => FiniteDesign.ind A z * Y z) / D.Pr A

/-- The [estimands](goal): `τ_dir = n⁻¹ ∑ᵢ {E(Yᵢ | Zᵢ = 1) − E(Yᵢ | Zᵢ = 0)}`,
`τ_ind = n⁻¹ ∑ᵢ ∑ⱼ Aᵢⱼ {E(Yᵢ | Zⱼ = 1) − E(Yᵢ | Zⱼ = 0)}`, and
`τ_gate = n⁻¹ ∑ᵢ {Yᵢ(1) − Yᵢ(0)}`, for [potential outcomes](hyp:y). -/
noncomputable def tau (y : U → (U → Bool) → ℝ) : Estimand → ℝ
  | .dir => (Fintype.card U : ℝ)⁻¹ *
      ∑ i, (condE D (y i) (fun z => z i = true) - condE D (y i) (fun z => z i = false))
  | .ind => (Fintype.card U : ℝ)⁻¹ * ∑ i, ∑ j, adj g i j *
      (condE D (y i) (fun z => z j = true) - condE D (y i) (fun z => z j = false))
  | .gate => (Fintype.card U : ℝ)⁻¹ * ∑ i, (y i (fun _ => true) - y i (fun _ => false))

/-- The [Horvitz–Thompson estimator](goal) `τ̂* = n⁻¹ ∑ᵢ ω_{*,i} Yᵢ`. -/
noncomputable def htEst (y : U → (U → Bool) → ℝ) (est : Estimand) (z : U → Bool) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * ∑ i, omega g D est i z * y i z

/-- Assumption 2(ii): [the probabilities in the denominators of the weights are
positive](goal). For the indirect effect these are the in-neighbors' probabilities. -/
def Positivity : Estimand → Prop
  | .dir => ∀ i, 0 < D.Pr (fun z => z i = true) ∧ 0 < D.Pr (fun z => z i = false)
  | .ind => ∀ i, ∀ j ∈ g.N i, 0 < D.Pr (fun z => z j = true) ∧ 0 < D.Pr (fun z => z j = false)
  | .gate => ∀ i, 0 < D.Pr (AllTreat (assignNbhd g i)) ∧ 0 < D.Pr (AllCtrl (assignNbhd g i))

/-- [The coordinates in `S` and those in `T` are independent](goal) under
[the assignment law](hyp:D): `E[F G] = E[F] E[G]` for every `F` reading only `S` and every `G`
reading only `T`. For a finite vector this is independence of `Z_S` and `Z_T`. -/
def IndepBlocks (S T : Finset U) : Prop :=
  ∀ F G : (U → Bool) → ℝ, DependsOnBlock S F → DependsOnBlock T G →
    D.E (fun z => F z * G z) = D.E F * D.E G

variable {K : ℕ}

/-- **Assumption 2.** (i) For every split `s` of positive probability under
[the split law](hyp:Q) and every fold `k`, `Z_{O_{*,I_k}}` is independent of `Z_{M_{T_{*,k}}}`
under [the assignment law](hyp:D), for [the training sets](hyp:T); (ii) positivity. The split is
independent of `Z`, so conditioning on it leaves the law `D`. -/
def Assumption2 (Q : FiniteDesign (U → Fin K)) (T : (U → Fin K) → Fin K → Finset U)
    (est : Estimand) : Prop :=
  (∀ s, Q.p s ≠ 0 → ∀ k, IndepBlocks D (foldSet g est s k) (nbhdUnion g (T s k)))
    ∧ Positivity g D est

/-- [The fitted functions use only the training data](goal): `f̂_k` under split `s` is a
function of the split, of [the outcomes](hyp:y) of the units in [`T_k`](hyp:T), and of the
assignments of the units in `M_{T_k}` (covariates are fixed, so they enter through the
covariate argument). -/
def UsesTrainingData {X : Type*} (y : U → (U → Bool) → ℝ) (T : (U → Fin K) → Fin K → Finset U)
    (fhat : (U → Fin K) → Fin K → (U → Bool) → X → ℝ) : Prop :=
  ∀ s k z z', (∀ i ∈ T s k, y i z = y i z') → (∀ j ∈ nbhdUnion g (T s k), z j = z' j) →
    fhat s k z = fhat s k z'

/-- The [cross-fitted estimator](goal)
`τ̂*^adj = n⁻¹ ∑ₖ ∑_{i ∈ I_k} ω_{*,i} {Yᵢ − f̂_{*,[k]}(Xᵢ)}` under split `s` and assignment `z`,
for [outcomes](hyp:y), [covariates](hyp:x) and [fitted functions](hyp:fhat). -/
noncomputable def adjEst {X : Type*} (y : U → (U → Bool) → ℝ) (x : U → X)
    (fhat : (U → Fin K) → Fin K → (U → Bool) → X → ℝ) (est : Estimand)
    (s : U → Fin K) (z : U → Bool) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * ∑ k, ∑ i ∈ fold s k, omega g D est i z * (y i z - fhat s k z (x i))

end Design

/-- The [expectation over an independent split and assignment](goal): `Q` the split law, `D`
the assignment law. -/
noncomputable def jointE {K : ℕ} (Q : FiniteDesign (U → Fin K)) (D : FiniteDesign (U → Bool))
    (F : (U → Fin K) → (U → Bool) → ℝ) : ℝ :=
  Q.E (fun s => D.E (F s))

/-! ### Sample splitting -/

/-- **Definition 1.** [Unit-level independent random splitting](goal): each unit is assigned
independently to one of [`K`](hyp:K) folds with probability `1/K`. -/
noncomputable def unitSplit (U : Type*) [Fintype U] [DecidableEq U] (K : ℕ) [NeZero K] :
    FiniteDesign (U → Fin K) :=
  prodDesign (fun _ : U => uniformDesign (Fin K))

/-- **Definition 2.** [Cluster-level independent random splitting](goal): each cluster of
[a fixed partition](hyp:c) is assigned independently and uniformly to one of [`K`](hyp:K) folds,
and every unit gets its cluster's fold. -/
noncomputable def clusterSplit {C : Type*} [Fintype C] [DecidableEq C] (c : U → C) (K : ℕ)
    [NeZero K] : FiniteDesign (U → Fin K) :=
  (prodDesign (fun _ : C => uniformDesign (Fin K))).map (fun σ i => σ (c i))

end ExperimentLib.YuZhaoLiu
