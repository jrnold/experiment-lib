/-
Yu, Airoldi, Borgs & Chayes (arXiv:2205.12803v2), appendix "Variance for General Linear
Estimators": the variance of `est(w, v)` under any design, under the completely randomized design
(CRD) and under cluster randomization.

Encoding. The paper writes the estimator as `Σ_i v_i α_i + Σ_i L_i z_i + Σ_{i<j} H_ij z_i z_j`.
We sum the quadratic part over all ordered pairs with a factor `1/2`:
`qstat L H z = Σ_i L_i z_i + (1/2) Σ_i Σ_j H_ij z_i z_j`. For symmetric `H` with zero diagonal
this is the paper's `Σ_{i<j}` sum (`half_sum_eq_ltPairs`, `qstat_eq_lt`, for any linear order on
the units). The aggregates are `sumL = Σ L_i`, `sumL2 = Σ L_i²`, `pairS = Σ_{i<j} H_ij`,
`pairQ = Σ_{i<j} H_ij²`, `deg i = Σ_{j≠i} H_ij`, `degSq = Σ_i deg_i²` and
`lhSum = Σ_i L_i deg_i = Σ_{j<k} (L_j + L_k) H_jk` (`pairS_eq_lt`, `pairQ_eq_lt`, `lhSum_eq_lt`).

Results.
* `linEst_eq` (decomposition): `est(w, v) = Σ_i v_i α_i + qstat L H` with the paper's
  `L_i = (w_i − v_i) α_i + w_i β_i + Σ_k v_k γ_ik` (`coefL`) and
  `H_ij = (w_i − v_i) γ_ji + (w_j − v_j) γ_ij` (`coefH`). It holds for every `θ`; the diagonal
  `H_ii = 2(w_i − v_i) γ_ii` vanishes when there are no self-edges, `γ_ii = 0` (`coefH_diag`),
  which the paper assumes silently and the CRD results below assume explicitly.
* `Var_qstat_general` (the paper's general variance, any design): `Var = Σ_{i,j} L_i L_j Cov(z_i,
  z_j) + 2 Σ_i Σ_{j<k} L_i H_jk Cov(z_i, z_j z_k) + Σ_{i<j} Σ_{k<l} H_ij H_kl Cov(z_i z_j, z_k
  z_l)`; `Var_linEst_general` applies it to `est(w, v)`.
* `Var_crd_qstat_mom`: under `crd k` the variance of `qstat` in terms of the moments
  `μ_m = crdMom n k m` (any `n`, `k ≤ n`).
* `Var_crd_qstat`, `Var_crd_linEst` (CRD subsection, corrected): for `n ≥ 4`, `Var` equals
  `crdVarFormula`, which is the paper's display with the `L–H` term doubled:
  `2 (1 − p) p (np − 1)/((n − 1)(n − 2)) · (n Σ_{j<k} (L_j + L_k) H_jk − 2 Σ_i L_i Σ_{j<k} H_jk)`.
  **Error in the paper**: the printed formula (`paperCRDVar`) has factor `1` there. The
  difference is exactly that term (`paperCRDVar_sub`), and it is nonzero on a four-unit example
  with one edge (`paperCRDVar_ne`). The paper's general display carries the `2` on the `L–H`
  covariance; it is lost when the CRD moments are substituted.
* `Var_clusterCRD_linEst` (cluster RD subsection, corrected): under cluster randomization
  (`clusterCRD π k`: `k` of the `T` clusters treated completely at random, `z_i = z'_{π i}`),
  `est(w, v) = Σ v α + qstat` at cluster level (`qstat_cluster`) with
  `L̃_τ = Σ_{π i = τ} L_i + Σ_{i<j, π i = π j = τ} H_ij` (`clusterL`) and
  `H̃_ττ' = Σ_{i<j, {π i, π j} = {τ, τ'}} H_ij` (`clusterH`, zero on the diagonal), so the variance
  is `crdVarFormula` at cluster level (`T ≥ 4`). It needs no self-edge assumption: any `H_ii` is
  absorbed into `L̃`. **Errors in the paper's cluster display** (`paperClusterVar`):
  its first term uses `(1/T) Σ (L'_τ + H'_ττ)²` but `((1/T) Σ L'_τ)²`, where the mean must also
  include `H'_ττ`. Its `L–H` and `H–H` terms use `H'_ττ' + H'_τ'τ` as the cluster pair
  coefficient. With `H'` as the paper defines it (symmetric in `τ, τ'`) that is `2 H̃_ττ'`, which
  leaves the `L–H` terms right but multiplies every `H–H` term by 4. With an oriented reading it
  is `H̃_ττ'`, and the `L–H` term then lacks the factor 2, as in the CRD case. Neither reading
  gives the variance: `paperClusterVar_mean_ne` (one edge inside a cluster, where only the squared
  mean is wrong) and `paperClusterVar_pair_ne` (one edge between clusters, where only the pair terms
  are).

Skipped: the cluster-stratified decomposition (appendix D.3, optional).
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.CRDMoments
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (crdMom crdMom_one crdMom_two crdMom_three crdMom_four)

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The quadratic statistic and its aggregates -/

/-- The [statistic](goal) `Σ_i L_i z_i + (1/2) Σ_{i,j} H_ij z_i z_j` with [linear
coefficients `L`](hyp:L) and [pair coefficients `H`](hyp:H). For symmetric `H` with zero diagonal
the quadratic part is the paper's `Σ_{i<j} H_ij z_i z_j`. -/
noncomputable def qstat (L : U → ℝ) (H : U → U → ℝ) (z : U → Bool) : ℝ :=
  ∑ i, L i * zr z i + (1 / 2) * ∑ i, ∑ j, H i j * (zr z i * zr z j)

/-- [`Σ_i L_i`](goal). -/
def sumL (L : U → ℝ) : ℝ := ∑ i, L i

/-- [`Σ_i L_i²`](goal). -/
def sumL2 (L : U → ℝ) : ℝ := ∑ i, L i ^ 2

/-- [`(1/2) Σ_{i,j} H_ij`](goal), the paper's `Σ_{i<j} H_ij` for symmetric `H` with zero
diagonal. -/
noncomputable def pairS (H : U → U → ℝ) : ℝ := (1 / 2) * ∑ i, ∑ j, H i j

/-- [`(1/2) Σ_{i,j} H_ij²`](goal), the paper's `Σ_{i<j} H_ij²`. -/
noncomputable def pairQ (H : U → U → ℝ) : ℝ := (1 / 2) * ∑ i, ∑ j, H i j ^ 2

/-- [`Σ_j H_ij`](goal), the paper's `Σ_{j≠i} H_ij` when `H_ii = 0`. -/
def deg (H : U → U → ℝ) (i : U) : ℝ := ∑ j, H i j

/-- [`Σ_i (Σ_j H_ij)²`](goal). -/
def degSq (H : U → U → ℝ) : ℝ := ∑ i, deg H i ^ 2

/-- [`Σ_i L_i Σ_j H_ij`](goal), the paper's `Σ_{j<k} (L_j + L_k) H_jk` for symmetric `H`. -/
def lhSum (L : U → ℝ) (H : U → U → ℝ) : ℝ := ∑ i, L i * deg H i

/-! ### Decomposition of the linear estimator -/

/-- The paper's [linear coefficient](goal) `L_i = (w_i − v_i) α_i + w_i β_i + Σ_k v_k γ_ik`. -/
def coefL (w v : U → ℝ) (θ : Params U) (i : U) : ℝ :=
  (w i - v i) * θ.α i + w i * θ.β i + ∑ k, v k * θ.γ i k

/-- The paper's [pair coefficient](goal) `H_ij = (w_i − v_i) γ_ji + (w_j − v_j) γ_ij`. -/
def coefH (w v : U → ℝ) (θ : Params U) (i j : U) : ℝ :=
  (w i - v i) * θ.γ j i + (w j - v j) * θ.γ i j

omit [Fintype U] [DecidableEq U] in
lemma coefH_symm (w v : U → ℝ) (θ : Params U) (i j : U) :
    coefH w v θ i j = coefH w v θ j i := by
  unfold coefH; ring

omit [Fintype U] [DecidableEq U] in
/-- With [no self-edges](hyp:hγ), [`H_ii = 0`](goal). -/
lemma coefH_diag (w v : U → ℝ) (θ : Params U) (hγ : ∀ i, θ.γ i i = 0) (i : U) :
    coefH w v θ i i = 0 := by
  simp [coefH, hγ]

omit [DecidableEq U] in
/-- **Decomposition.** For [any parameters, weights and assignment](hyp:w,v,θ,z),
[`est(w, v) = Σ_i v_i α_i + Σ_i L_i z_i + (1/2) Σ_{i,j} H_ij z_i z_j`](goal). -/
theorem linEst_eq (w v : U → ℝ) (θ : Params U) (z : U → Bool) :
    linEst w v θ z = ∑ i, v i * θ.α i + qstat (coefL w v θ) (coefH w v θ) z := by
  have hpt : ∀ i, (w i * zr z i + v i * (1 - zr z i)) * θ.Y i z =
      v i * θ.α i + ((w i - v i) * θ.α i + w i * θ.β i) * zr z i +
        ∑ k, (v i * θ.γ k i * zr z k + (w i - v i) * θ.γ k i * (zr z i * zr z k)) := by
    intro i
    have h := zr_sq z i
    unfold Params.Y
    rw [mul_add, Finset.mul_sum]
    congr 1
    · linear_combination (θ.β i * (w i - v i)) * h
    · exact Finset.sum_congr rfl fun k _ => by ring
  have e1 : ∑ i, ∑ k, v i * θ.γ k i * zr z k = ∑ i, (∑ k, v k * θ.γ i k) * zr z i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have e2 : (1 / 2) * ∑ i, ∑ j, coefH w v θ i j * (zr z i * zr z j) =
      ∑ i, ∑ k, (w i - v i) * θ.γ k i * (zr z i * zr z k) := by
    have hB : ∑ i, ∑ j, (w j - v j) * θ.γ i j * (zr z i * zr z j) =
        ∑ i, ∑ j, (w i - v i) * θ.γ j i * (zr z i * zr z j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    unfold coefH
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hB]
    ring
  have e3 : ∑ i, coefL w v θ i * zr z i =
      ∑ i, ((w i - v i) * θ.α i + w i * θ.β i) * zr z i +
        ∑ i, (∑ k, v k * θ.γ i k) * zr z i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold coefL; ring
  unfold linEst qstat
  rw [Finset.sum_congr rfl fun i _ => hpt i]
  simp only [Finset.sum_add_distrib]
  rw [e1, e2, e3]
  ring

/-! ### The paper's `i < j` sums -/

section Order

variable [LinearOrder U]

/-- The [ordered pairs `(i, j)` with `i < j`](goal). -/
def ltPairs : Finset (U × U) := univ.filter (fun p => p.1 < p.2)

omit [DecidableEq U] in
/-- For [a symmetric function with zero diagonal](hyp:f,hf,hd), [half its sum over all ordered
pairs is its sum over the pairs `i < j`](goal). -/
lemma half_sum_eq_ltPairs (f : U → U → ℝ) (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (1 / 2) * ∑ i, ∑ j, f i j = ∑ p ∈ ltPairs, f p.1 p.2 := by
  have hsplit : ∀ p : U × U, f p.1 p.2 =
      (if p.1 < p.2 then f p.1 p.2 else 0) + (if p.2 < p.1 then f p.2 p.1 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, hd]
    · simp [h, not_lt.2 h.le, hf]
  have hswap : ∑ p : U × U, (if p.2 < p.1 then f p.2 p.1 else 0) =
      ∑ p : U × U, (if p.1 < p.2 then f p.1 p.2 else 0) :=
    Fintype.sum_equiv (Equiv.prodComm U U) _ _ fun p => rfl
  rw [← Fintype.sum_prod_type', Finset.sum_congr rfl fun p _ => hsplit p,
    Finset.sum_add_distrib, hswap, ltPairs, Finset.sum_filter]
  ring

omit [DecidableEq U] in
/-- For [symmetric `H`](hyp:hsym) with [zero diagonal](hyp:hdiag), [`qstat` is the paper's
`Σ_i L_i z_i + Σ_{i<j} H_ij z_i z_j`](goal). -/
lemma qstat_eq_lt (L : U → ℝ) (H : U → U → ℝ) (hsym : ∀ i j, H i j = H j i)
    (hdiag : ∀ i, H i i = 0) (z : U → Bool) :
    qstat L H z = ∑ i, L i * zr z i + ∑ p ∈ ltPairs, H p.1 p.2 * (zr z p.1 * zr z p.2) := by
  unfold qstat
  rw [half_sum_eq_ltPairs (fun i j => H i j * (zr z i * zr z j))
    (fun i j => by rw [hsym]; ring) (fun i => by simp [hdiag])]

omit [DecidableEq U] in
/-- [`pairS H = Σ_{i<j} H_ij`](goal) for [symmetric `H` with zero diagonal](hyp:hsym,hdiag). -/
lemma pairS_eq_lt (H : U → U → ℝ) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 0) :
    pairS H = ∑ p ∈ ltPairs, H p.1 p.2 :=
  half_sum_eq_ltPairs H hsym hdiag

omit [DecidableEq U] in
/-- [`pairQ H = Σ_{i<j} H_ij²`](goal) for [symmetric `H` with zero diagonal](hyp:hsym,hdiag). -/
lemma pairQ_eq_lt (H : U → U → ℝ) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 0) :
    pairQ H = ∑ p ∈ ltPairs, H p.1 p.2 ^ 2 :=
  half_sum_eq_ltPairs (fun i j => H i j ^ 2) (fun i j => by rw [hsym])
    (fun i => by simp [hdiag])

omit [DecidableEq U] in
/-- [`lhSum L H = Σ_{j<k} (L_j + L_k) H_jk`](goal) for [symmetric `H` with zero
diagonal](hyp:hsym,hdiag). -/
lemma lhSum_eq_lt (L : U → ℝ) (H : U → U → ℝ) (hsym : ∀ i j, H i j = H j i)
    (hdiag : ∀ i, H i i = 0) :
    lhSum L H = ∑ p ∈ ltPairs, (L p.1 + L p.2) * H p.1 p.2 := by
  rw [← half_sum_eq_ltPairs (fun j k => (L j + L k) * H j k)
    (fun i j => by rw [hsym]; ring) (fun i => by simp [hdiag])]
  have h2 : ∑ j, ∑ k, L k * H j k = ∑ j, L j * deg H j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym]
  have h1 : ∑ j, ∑ k, L j * H j k = ∑ j, L j * deg H j :=
    Finset.sum_congr rfl fun j _ => by rw [deg, Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h1, h2, lhSum]
  ring

end Order

/-! ### The general variance (any design) -/

/-- `Var(X + Y) = Var X + 2 Cov(X, Y) + Var Y` for [any design and statistics](hyp:D,X,Y). -/
lemma Var_add' {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (X Y : Ω → ℝ) :
    D.Var (fun z => X z + Y z) = D.Var X + 2 * D.Cov X Y + D.Var Y := by
  rw [FiniteDesign.Var_eq, FiniteDesign.Var_eq, FiniteDesign.Var_eq, FiniteDesign.Cov_eq,
    FiniteDesign.E_add]
  have h : (fun z => (X z + Y z) ^ 2) =
      fun z => X z ^ 2 + (2 * (X z * Y z) + Y z ^ 2) := funext fun z => by ring
  rw [h, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul]
  ring

/-- Adding [a constant](hyp:c) does not change [the variance](goal). -/
lemma Var_const_add {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (c : ℝ) (X : Ω → ℝ) :
    D.Var (fun z => c + X z) = D.Var X := by
  unfold FiniteDesign.Var
  rw [FiniteDesign.E_add, FiniteDesign.E_const]
  exact D.E_congr fun z => by ring

/-- **General variance.** Under [any design](hyp:D), for [symmetric `H`](hyp:hsym) with [zero
diagonal](hyp:hdiag), [`Var(qstat) = Σ_{i,j} L_i L_j Cov(z_i, z_j) + 2 Σ_i Σ_{j<k} L_i H_jk
Cov(z_i, z_j z_k) + Σ_{i<j} Σ_{k<l} H_ij H_kl Cov(z_i z_j, z_k z_l)`](goal). -/
theorem Var_qstat_general [LinearOrder U] (D : FiniteDesign (U → Bool)) (L : U → ℝ)
    (H : U → U → ℝ) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 0) :
    D.Var (qstat L H) =
      ∑ i, ∑ j, L i * L j * D.Cov (fun z => zr z i) (fun z => zr z j) +
      2 * ∑ i, ∑ p ∈ ltPairs, L i * H p.1 p.2 *
        D.Cov (fun z => zr z i) (fun z => zr z p.1 * zr z p.2) +
      ∑ p ∈ ltPairs, ∑ p' ∈ ltPairs, H p.1 p.2 * H p'.1 p'.2 *
        D.Cov (fun z => zr z p.1 * zr z p.2) (fun z => zr z p'.1 * zr z p'.2) := by
  rw [D.Var_congr (qstat_eq_lt L H hsym hdiag), Var_add',
    D.Var_linear_comb univ L (fun i z => zr z i),
    D.Cov_linear_comb univ ltPairs L (fun p => H p.1 p.2) (fun i z => zr z i)
      (fun p z => zr z p.1 * zr z p.2),
    D.Var_linear_comb ltPairs (fun p => H p.1 p.2) (fun p z => zr z p.1 * zr z p.2)]

/-- **General variance of `est(w, v)`.** Under [any design](hyp:D) and with [no
self-edges](hyp:hγ), [`Var(est(w, v))` is the paper's general display with its `L` and
`H`](goal). -/
theorem Var_linEst_general [LinearOrder U] (D : FiniteDesign (U → Bool)) (w v : U → ℝ)
    (θ : Params U) (hγ : ∀ i, θ.γ i i = 0) :
    D.Var (linEst w v θ) =
      ∑ i, ∑ j, coefL w v θ i * coefL w v θ j * D.Cov (fun z => zr z i) (fun z => zr z j) +
      2 * ∑ i, ∑ p ∈ ltPairs, coefL w v θ i * coefH w v θ p.1 p.2 *
        D.Cov (fun z => zr z i) (fun z => zr z p.1 * zr z p.2) +
      ∑ p ∈ ltPairs, ∑ p' ∈ ltPairs, coefH w v θ p.1 p.2 * coefH w v θ p'.1 p'.2 *
        D.Cov (fun z => zr z p.1 * zr z p.2) (fun z => zr z p'.1 * zr z p'.2) := by
  rw [D.Var_congr (linEst_eq w v θ), Var_const_add]
  exact Var_qstat_general D _ _ (coefH_symm w v θ) (coefH_diag w v θ hγ)

/-! ### Complete randomization -/

omit [DecidableEq U] in
/-- Pull a constant out of a double sum. -/
lemma sum2_const_mul (c : ℝ) (f : U → U → ℝ) :
    ∑ i, ∑ j, c * f i j = c * ∑ i, ∑ j, f i j := by
  simp only [Finset.mul_sum]

omit [DecidableEq U] in
/-- Pull a constant out of a triple sum. -/
lemma sum3_const_mul (c : ℝ) (f : U → U → U → ℝ) :
    ∑ i, ∑ j, ∑ l, c * f i j l = c * ∑ i, ∑ j, ∑ l, f i j l := by
  simp only [Finset.mul_sum]

omit [DecidableEq U] in
/-- Pull a constant out of a quadruple sum. -/
lemma sum4_const_mul (c : ℝ) (f : U → U → U → U → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, c * f i j k l = c * ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  simp only [Finset.mul_sum]

section CRD

variable (k : ℕ) (hk : k ≤ Fintype.card U) (L : U → ℝ) (H : U → U → ℝ)

omit [DecidableEq U] in
/-- Pointwise square of `qstat`. -/
lemma qstat_sq (z : U → Bool) :
    qstat L H z ^ 2 =
      ∑ i, ∑ j, L i * L j * (zr z i * zr z j) +
      ∑ i, ∑ j, ∑ l, L i * H j l * (zr z i * zr z j * zr z l) +
      (1 / 4) * ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l * (zr z i * zr z j * zr z k' * zr z l) := by
  have hA : (∑ i, L i * zr z i) * (∑ i, L i * zr z i) =
      ∑ i, ∑ j, L i * L j * (zr z i * zr z j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hAB : (∑ i, L i * zr z i) * (∑ i, ∑ j, H i j * (zr z i * zr z j)) =
      ∑ i, ∑ j, ∑ l, L i * H j l * (zr z i * zr z j * zr z l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hBB : (∑ i, ∑ j, H i j * (zr z i * zr z j)) * (∑ i, ∑ j, H i j * (zr z i * zr z j)) =
      ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l * (zr z i * zr z j * zr z k' * zr z l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  unfold qstat
  rw [show ∀ a b : ℝ, (a + 1 / 2 * b) ^ 2 = a * a + a * b + 1 / 4 * (b * b) from
    fun a b => by ring, hA, hAB, hBB]

/-- **Mean under CRD.** For [zero-diagonal `H`](hyp:hdiag), [`E[qstat] = μ₁ Σ L_i + μ₂ Σ_{i<j}
H_ij`](goal). -/
lemma E_crd_qstat (hdiag : ∀ i, H i i = 0) :
    (crd k hk).E (qstat L H) =
      crdMom (Fintype.card U) k 1 * sumL L + crdMom (Fintype.card U) k 2 * pairS H := by
  unfold qstat
  rw [FiniteDesign.E_add, FiniteDesign.E_sum, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_sum, FiniteDesign.E_const_mul, E_crd_one, E_crd_mm k hk]
  have hd : ∑ i, ∑ j, H i j * kd i j = 0 := by simp [kd, hdiag]
  have : ∀ i j, H i j * (crdMom (Fintype.card U) k 2 +
      (crdMom (Fintype.card U) k 1 - crdMom (Fintype.card U) k 2) * kd i j) =
      crdMom (Fintype.card U) k 2 * H i j +
        (crdMom (Fintype.card U) k 1 - crdMom (Fintype.card U) k 2) * (H i j * kd i j) :=
    fun i j => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hd, sumL, pairS, ← Finset.sum_mul]
  ring

/-- **Variance under CRD, moment form.** For [symmetric `H`](hyp:hsym) with [zero
diagonal](hyp:hdiag), [`Var(qstat) = μ₂ S_L² + (μ₁ − μ₂) S_{L²} + 2μ₃ S_L S + 2(μ₂ − μ₃) LH +
μ₄ S² + (μ₃ − μ₄) ΣD² + (μ₂ − 2μ₃ + μ₄) Q − (μ₁ S_L + μ₂ S)²`](goal), with `μ_m = crdMom n k
m`. -/
theorem Var_crd_qstat_mom (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 0) :
    (crd k hk).Var (qstat L H) =
      crdMom (Fintype.card U) k 2 * sumL L ^ 2 +
      (crdMom (Fintype.card U) k 1 - crdMom (Fintype.card U) k 2) * sumL2 L +
      2 * crdMom (Fintype.card U) k 3 * sumL L * pairS H +
      2 * (crdMom (Fintype.card U) k 2 - crdMom (Fintype.card U) k 3) * lhSum L H +
      crdMom (Fintype.card U) k 4 * pairS H ^ 2 +
      (crdMom (Fintype.card U) k 3 - crdMom (Fintype.card U) k 4) * degSq H +
      (crdMom (Fintype.card U) k 2 - 2 * crdMom (Fintype.card U) k 3 +
        crdMom (Fintype.card U) k 4) * pairQ H -
      (crdMom (Fintype.card U) k 1 * sumL L + crdMom (Fintype.card U) k 2 * pairS H) ^ 2 := by
  set μ1 := crdMom (Fintype.card U) k 1
  set μ2 := crdMom (Fintype.card U) k 2
  set μ3 := crdMom (Fintype.card U) k 3
  set μ4 := crdMom (Fintype.card U) k 4
  rw [FiniteDesign.Var_eq, E_crd_qstat k hk L H hdiag, (crd k hk).E_congr (qstat_sq L H)]
  rw [FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul]
  simp only [FiniteDesign.E_sum, FiniteDesign.E_const_mul]
  -- substitute the moments
  have h2 : ∀ i j, L i * L j * (crd k hk).E (fun z => zr z i * zr z j) =
      μ2 * (L i * L j) + (μ1 - μ2) * (L i * L j * kd i j) := fun i j => by
    rw [E_crd_mm k hk]; ring
  have h3 : ∀ i j l, L i * H j l * (crd k hk).E (fun z => zr z i * zr z j * zr z l) =
      μ3 * (L i * H j l) + (μ2 - μ3) * (L i * H j l * kd i j) +
        (μ2 - μ3) * (L i * H j l * kd i l) := fun i j l => by
    by_cases hjl : j = l
    · subst hjl; simp [hdiag]
    · rw [E_crd_m3 k hk i j l hjl]; ring
  have h4 : ∀ i j k' l, H i j * H k' l *
      (crd k hk).E (fun z => zr z i * zr z j * zr z k' * zr z l) =
      μ4 * (H i j * H k' l) +
      (μ3 - μ4) * (H i j * H k' l * kd k' i) + (μ3 - μ4) * (H i j * H k' l * kd k' j) +
      (μ3 - μ4) * (H i j * H k' l * kd l i) + (μ3 - μ4) * (H i j * H k' l * kd l j) +
      (μ2 - 2 * μ3 + μ4) * (H i j * H k' l * (kd k' i * kd l j)) +
      (μ2 - 2 * μ3 + μ4) * (H i j * H k' l * (kd k' j * kd l i)) := fun i j k' l => by
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · by_cases hkl : k' = l
      · subst hkl; simp [hdiag]
      · rw [E_crd_m4 k hk i j k' l hij hkl]; ring
  -- evaluate the basic sums
  have s1 : ∑ i, ∑ j, L i * L j = sumL L ^ 2 := by
    rw [sumL, sq, Finset.sum_mul_sum]
  have s2 : ∑ i, ∑ j, L i * L j * kd i j = sumL2 L := by
    simp [kd, sumL2, sq]
  have s3 : ∑ i, ∑ j, ∑ l, L i * H j l = sumL L * (2 * pairS H) := by
    rw [sumL, pairS]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have s4 : ∑ i, ∑ j, ∑ l, L i * H j l * kd i j = lhSum L H := by
    simp [kd, lhSum, deg, Finset.mul_sum]
  have s5 : ∑ i, ∑ j, ∑ l, L i * H j l * kd i l = lhSum L H := by
    simp only [kd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    unfold lhSum deg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym]
  have s6 : ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l = (2 * pairS H) ^ 2 := by
    rw [pairS]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have s7 : ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l * kd k' i = degSq H := by
    simp only [kd, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deg, sq, Finset.sum_mul_sum]
  have s8 : ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l * kd k' j = degSq H := by
    simp only [kd, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deg, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hsym]
  have s9 : ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l * kd l i = degSq H := by
    simp only [kd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deg, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [hsym l i]
  have s10 : ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l * kd l j = degSq H := by
    simp only [kd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deg, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [hsym i j, hsym l j]
  have s11 : ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l * (kd k' i * kd l j) = 2 * pairQ H := by
    simp only [kd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [pairQ]; simp only [sq]; ring
  have s12 : ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l * (kd k' j * kd l i) = 2 * pairQ H := by
    simp only [kd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [pairQ, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i, sq]
  have T1 : ∑ i, ∑ j, L i * L j * (crd k hk).E (fun z => zr z i * zr z j) =
      μ2 * sumL L ^ 2 + (μ1 - μ2) * sumL2 L := by
    simp only [h2, Finset.sum_add_distrib, sum2_const_mul]
    rw [s1, s2]
  have T2 : ∑ i, ∑ j, ∑ l, L i * H j l * (crd k hk).E (fun z => zr z i * zr z j * zr z l) =
      μ3 * (sumL L * (2 * pairS H)) + (μ2 - μ3) * lhSum L H + (μ2 - μ3) * lhSum L H := by
    simp only [h3, Finset.sum_add_distrib, sum3_const_mul]
    rw [s3, s4, s5]
  have T3 : ∑ i, ∑ j, ∑ k', ∑ l, H i j * H k' l *
      (crd k hk).E (fun z => zr z i * zr z j * zr z k' * zr z l) =
      μ4 * (2 * pairS H) ^ 2 + (μ3 - μ4) * degSq H + (μ3 - μ4) * degSq H +
        (μ3 - μ4) * degSq H + (μ3 - μ4) * degSq H + (μ2 - 2 * μ3 + μ4) * (2 * pairQ H) +
        (μ2 - 2 * μ3 + μ4) * (2 * pairQ H) := by
    simp only [h4, Finset.sum_add_distrib, sum4_const_mul]
    rw [s6, s7, s8, s9, s10, s11, s12]
  rw [T1, T2, T3]
  ring

end CRD

/-! ### The closed form under complete randomization -/

/-- The [treated fraction](goal) `p = k/n` of [`crd k`](hyp:k) on [the units `U`](hyp:U). -/
noncomputable def crdP (U : Type*) [Fintype U] (k : ℕ) : ℝ := (k : ℝ) / nU U

/-- The [corrected closed-form CRD variance](goal) of `qstat L H` with [`k` treated](hyp:k), `n =
|U|`, `p = k/n`:
`(1 − p) p n²/(n − 1) · ((1/n) Σ L_i² − ((1/n) Σ L_i)²)
 + 2 (1 − p) p (np − 1)/((n − 1)(n − 2)) · (n LH − 2 Σ L_i · S)
 + p ((np − 1)/(n − 1)) (((np − 2)/(n − 2)) ((np − 3)/(n − 3)) − p (np − 1)/(n − 1)) S²
 + np(1 − p)(np − 1)(np − 2)/((n − 1)(n − 2)(n − 3)) · Σ_i D_i²
 + np(1 − p)(np − 1)/((n − 1)(n − 2)) · (1 − (np − 2)/(n − 3)) · Q`. -/
noncomputable def crdVarFormula (U : Type*) [Fintype U] (k : ℕ) (L : U → ℝ) (H : U → U → ℝ) :
    ℝ :=
  (1 - crdP U k) * crdP U k * nU U ^ 2 / (nU U - 1) *
      ((1 / nU U) * sumL2 L - ((1 / nU U) * sumL L) ^ 2) +
    2 * ((1 - crdP U k) * crdP U k * (nU U * crdP U k - 1) / ((nU U - 1) * (nU U - 2))) *
      (nU U * lhSum L H - 2 * sumL L * pairS H) +
    crdP U k * ((nU U * crdP U k - 1) / (nU U - 1)) *
      (((nU U * crdP U k - 2) / (nU U - 2)) * ((nU U * crdP U k - 3) / (nU U - 3)) -
        crdP U k * ((nU U * crdP U k - 1) / (nU U - 1))) * pairS H ^ 2 +
    nU U * crdP U k * (1 - crdP U k) * (nU U * crdP U k - 1) * (nU U * crdP U k - 2) /
      ((nU U - 1) * (nU U - 2) * (nU U - 3)) * degSq H +
    nU U * crdP U k * (1 - crdP U k) * (nU U * crdP U k - 1) / ((nU U - 1) * (nU U - 2)) *
      (1 - (nU U * crdP U k - 2) / (nU U - 3)) * pairQ H

/-- The paper's [printed CRD variance](goal): `crdVarFormula` with factor `1` instead of `2` on
the `L–H` term. -/
noncomputable def paperCRDVar (U : Type*) [Fintype U] (k : ℕ) (L : U → ℝ) (H : U → U → ℝ) :
    ℝ :=
  (1 - crdP U k) * crdP U k * nU U ^ 2 / (nU U - 1) *
      ((1 / nU U) * sumL2 L - ((1 / nU U) * sumL L) ^ 2) +
    ((1 - crdP U k) * crdP U k * (nU U * crdP U k - 1) / ((nU U - 1) * (nU U - 2))) *
      (nU U * lhSum L H - 2 * sumL L * pairS H) +
    crdP U k * ((nU U * crdP U k - 1) / (nU U - 1)) *
      (((nU U * crdP U k - 2) / (nU U - 2)) * ((nU U * crdP U k - 3) / (nU U - 3)) -
        crdP U k * ((nU U * crdP U k - 1) / (nU U - 1))) * pairS H ^ 2 +
    nU U * crdP U k * (1 - crdP U k) * (nU U * crdP U k - 1) * (nU U * crdP U k - 2) /
      ((nU U - 1) * (nU U - 2) * (nU U - 3)) * degSq H +
    nU U * crdP U k * (1 - crdP U k) * (nU U * crdP U k - 1) / ((nU U - 1) * (nU U - 2)) *
      (1 - (nU U * crdP U k - 2) / (nU U - 3)) * pairQ H

/-- **CRD variance (corrected).** Under [`crd k`](hyp:k,hk) on [at least four units](hyp:hn),
for [symmetric `H`](hyp:hsym) with [zero diagonal](hyp:hdiag), [`Var(qstat L H) =
crdVarFormula`](goal). -/
theorem Var_crd_qstat (k : ℕ) (hk : k ≤ Fintype.card U) (hn : 4 ≤ Fintype.card U)
    (L : U → ℝ) (H : U → U → ℝ) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 0) :
    (crd k hk).Var (qstat L H) = crdVarFormula U k L H := by
  rw [Var_crd_qstat_mom k hk L H hsym hdiag, crdMom_one, crdMom_two, crdMom_three, crdMom_four]
  unfold crdVarFormula crdP nU
  have h4 : (4 : ℝ) ≤ Fintype.card U := by exact_mod_cast hn
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by intro h; linarith
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (Fintype.card U : ℝ) - 2 ≠ 0 := by intro h; linarith
  have h3 : (Fintype.card U : ℝ) - 3 ≠ 0 := by intro h; linarith
  field_simp
  ring

/-- **CRD variance of `est(w, v)` (corrected).** Under [`crd k`](hyp:k,hk) on [at least four
units](hyp:hn) and with [no self-edges](hyp:hγ), [`Var(est(w, v)) = crdVarFormula` with the paper's
`L` and `H`](goal). -/
theorem Var_crd_linEst (k : ℕ) (hk : k ≤ Fintype.card U) (hn : 4 ≤ Fintype.card U)
    (w v : U → ℝ) (θ : Params U) (hγ : ∀ i, θ.γ i i = 0) :
    (crd k hk).Var (linEst w v θ) = crdVarFormula U k (coefL w v θ) (coefH w v θ) := by
  rw [(crd k hk).Var_congr (linEst_eq w v θ), Var_const_add]
  exact Var_crd_qstat k hk hn _ _ (coefH_symm w v θ) (coefH_diag w v θ hγ)

omit [DecidableEq U] in
/-- **The printed formula misses a factor 2.** For [any coefficients](hyp:L,H), [the paper's
printed CRD variance minus the corrected one is `−(1 − p) p (np − 1)/((n − 1)(n − 2)) · (n LH −
2 Σ L_i · S)`](goal). -/
theorem paperCRDVar_sub (k : ℕ) (L : U → ℝ) (H : U → U → ℝ) :
    paperCRDVar U k L H - crdVarFormula U k L H =
      -((1 - crdP U k) * crdP U k * (nU U * crdP U k - 1) / ((nU U - 1) * (nU U - 2)) *
        (nU U * lhSum L H - 2 * sumL L * pairS H)) := by
  unfold paperCRDVar crdVarFormula
  ring

/-- The four-unit example: baseline `1` at unit `0`, one edge `1 → 0` of effect `1`. -/
def exθ : Params (Fin 4) where
  α := fun i => if i = 0 then 1 else 0
  β := fun _ => 0
  γ := fun a b => if a = 1 ∧ b = 0 then 1 else 0

/-- **The printed CRD formula is not the variance.** With [`n = 4` units, `k = 2` treated,
`w = 1`, `v = 0` and one edge](hyp:exθ), [the variance of the estimator
`est(1, 0)` differs from the paper's printed formula](goal). The values are `5/9` and `17/36`, a
difference of `1/12` (computed in the Python mirror, not part of this statement). -/
theorem paperCRDVar_ne :
    (crd (U := Fin 4) 2 (by simp)).Var (linEst (fun _ => 1) (fun _ => 0) exθ) ≠
      paperCRDVar (Fin 4) 2 (coefL (fun _ => 1) (fun _ => 0) exθ)
        (coefH (fun _ => 1) (fun _ => 0) exθ) := by
  have hγ : ∀ i, exθ.γ i i = 0 := by
    intro i
    simp only [exθ]
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) (by decide)
    · rfl
  rw [Var_crd_linEst 2 (by simp) (by simp) _ _ exθ hγ]
  intro h
  have hd := paperCRDVar_sub 2 (coefL (fun _ => 1) (fun _ => 0) exθ)
    (coefH (fun _ => 1) (fun _ => 0) exθ)
  rw [← h, sub_self] at hd
  simp [crdP, nU, sumL, pairS, lhSum, deg, coefL, coefH, exθ, Fin.sum_univ_four] at hd
  norm_num at hd


/-! ### Cluster randomization -/

section Cluster

variable {C : Type*} [Fintype C] [DecidableEq C] (π : U → C)

/-- The [block sum](goal) `Σ_{π i = τ} Σ_{π j = τ'} H_ij` of [the pair coefficients](hyp:H)
between [clusters `τ` and `τ'`](hyp:τ,τ') under [the cluster map `π`](hyp:π). -/
def blockSum (H : U → U → ℝ) (τ τ' : C) : ℝ :=
  ∑ i ∈ univ.filter (fun i => π i = τ), ∑ j ∈ univ.filter (fun j => π j = τ'), H i j

/-- The [cluster-level linear coefficient](goal)
`L̃_τ = Σ_{π i = τ} L_i + (1/2) Σ_{π i = π j = τ} H_ij`; for symmetric `H` with zero diagonal
the second sum is the paper's `Σ_{i<j, π i = π j = τ} H_ij`. -/
noncomputable def clusterL (L : U → ℝ) (H : U → U → ℝ) (τ : C) : ℝ :=
  ∑ i ∈ univ.filter (fun i => π i = τ), L i + (1 / 2) * blockSum π H τ τ

/-- The [cluster-level pair coefficient](goal) `H̃_ττ' = Σ_{π i = τ, π j = τ'} H_ij` for
`τ ≠ τ'` and `0` on the diagonal; for symmetric `H` it is the paper's
`Σ_{i<j, {π i, π j} = {τ, τ'}} H_ij`. -/
def clusterH (H : U → U → ℝ) (τ τ' : C) : ℝ := if τ = τ' then 0 else blockSum π H τ τ'

omit [DecidableEq U] [Fintype C] in
lemma clusterH_symm (H : U → U → ℝ) (hsym : ∀ i j, H i j = H j i) (τ τ' : C) :
    clusterH π H τ τ' = clusterH π H τ' τ := by
  unfold clusterH blockSum
  by_cases h : τ = τ'
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hsym i j

omit [DecidableEq U] [Fintype C] in
lemma clusterH_diag (H : U → U → ℝ) (τ : C) : clusterH π H τ τ = 0 := by
  simp [clusterH]

omit [DecidableEq U] in
lemma sum_fiber (f : U → ℝ) : ∑ i, f i = ∑ τ, ∑ i ∈ univ.filter (fun i => π i = τ), f i :=
  (Finset.sum_fiberwise univ π f).symm

omit [DecidableEq U] in
/-- **Cluster reduction.** For [a cluster assignment `z'`](hyp:z'), [`qstat L H` at the unit
assignment `z_i = z'_{π i}` equals `qstat L̃ H̃ z'` at cluster level](goal). -/
theorem qstat_cluster (L : U → ℝ) (H : U → U → ℝ) (z' : C → Bool) :
    qstat L H (fun i => z' (π i)) = qstat (clusterL π L H) (clusterH π H) z' := by
  have hz : ∀ i, zr (fun i => z' (π i)) i = zr z' (π i) := fun i => rfl
  have hA : ∑ i, L i * zr z' (π i) =
      ∑ τ, (∑ i ∈ univ.filter (fun i => π i = τ), L i) * zr z' τ := by
    rw [sum_fiber π]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  have hB : ∑ i, ∑ j, H i j * (zr z' (π i) * zr z' (π j)) =
      ∑ τ, ∑ τ', blockSum π H τ τ' * (zr z' τ * zr z' τ') := by
    rw [sum_fiber π]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl fun i _ =>
      sum_fiber π (fun j => H i j * (zr z' (π i) * zr z' (π j))), Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    unfold blockSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]
  have hsplit : ∀ τ τ', blockSum π H τ τ' * (zr z' τ * zr z' τ') =
      clusterH π H τ τ' * (zr z' τ * zr z' τ') +
        (if τ = τ' then blockSum π H τ τ * zr z' τ else 0) := by
    intro τ τ'
    unfold clusterH
    by_cases h : τ = τ'
    · subst h; simp [zr_sq]
    · simp [h]
  unfold qstat
  simp only [hz]
  rw [hA, hB]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold clusterL
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun τ _ => mul_assoc (1 / 2 : ℝ) (blockSum π H τ τ) (zr z' τ),
    ← Finset.mul_sum]
  ring

/-- Transfer of variance across a pushforward. -/
lemma Var_map' {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (D : FiniteDesign Ω) (f : Ω → Ω')
    (X : Ω' → ℝ) : (D.map f).Var X = D.Var (fun z => X (f z)) := by
  unfold FiniteDesign.Var
  rw [FiniteDesign.E_map, FiniteDesign.E_map]

/-- The [cluster-randomized design](goal): [`k` of the clusters](hyp:k,hk) are treated completely
at random and [every unit takes its cluster's treatment](hyp:π), `z_i = z'_{π i}`. -/
noncomputable def clusterCRD (k : ℕ) (hk : k ≤ Fintype.card C) : FiniteDesign (U → Bool) :=
  (crd (U := C) k hk).map (fun z' i => z' (π i))

/-- **Cluster RD variance (corrected).** Under [cluster randomization of `k` of `T ≥ 4`
clusters](hyp:k,hk,hT), [`Var(est(w, v))` is the CRD closed form at cluster level with
coefficients `L̃` and `H̃`](goal). No self-edge assumption is needed. -/
theorem Var_clusterCRD_linEst (k : ℕ) (hk : k ≤ Fintype.card C) (hT : 4 ≤ Fintype.card C)
    (w v : U → ℝ) (θ : Params U) :
    (clusterCRD π k hk).Var (linEst w v θ) =
      crdVarFormula C k (clusterL π (coefL w v θ) (coefH w v θ))
        (clusterH π (coefH w v θ)) := by
  unfold clusterCRD
  rw [Var_map', (crd k hk).Var_congr (fun z' => by rw [linEst_eq, qstat_cluster]),
    Var_const_add]
  exact Var_crd_qstat k hk hT _ _ (clusterH_symm π _ (coefH_symm w v θ)) (clusterH_diag π _)

/-- The paper's [printed cluster-randomized variance](goal) (appendix D.2) with [`k` of the `T`
clusters treated](hyp:k), `p = k/T`, in terms of [the cluster sums `L'_τ`](hyp:Lp), [the
within-cluster pair sums `H'_ττ`](hyp:Hd) and [the coefficient `G_ττ' = H'_ττ' + H'_τ'τ` of a pair
of clusters](hyp:G). The sums over `τ < τ'` are written with `lhSum`, `pairS` and `pairQ`. The
squared mean in the first term omits `H'_ττ`, as printed. -/
noncomputable def paperClusterVar (C : Type*) [Fintype C] (k : ℕ) (Lp Hd : C → ℝ)
    (G : C → C → ℝ) : ℝ :=
  (1 - crdP C k) * crdP C k * nU C ^ 2 / (nU C - 1) *
      ((1 / nU C) * ∑ τ, (Lp τ + Hd τ) ^ 2 - ((1 / nU C) * ∑ τ, Lp τ) ^ 2) +
    nU C * (1 - crdP C k) * crdP C k * (nU C * crdP C k - 1) / ((nU C - 1) * (nU C - 2)) *
      lhSum (fun τ => Lp τ + Hd τ) G -
    2 * (1 - crdP C k) * crdP C k * (nU C * crdP C k - 1) / ((nU C - 1) * (nU C - 2)) *
      ((∑ τ, (Lp τ + Hd τ)) * pairS G) +
    crdP C k * ((nU C * crdP C k - 1) / (nU C - 1)) *
      (((nU C * crdP C k - 2) / (nU C - 2)) * ((nU C * crdP C k - 3) / (nU C - 3)) -
        crdP C k * ((nU C * crdP C k - 1) / (nU C - 1))) * pairS G ^ 2 +
    nU C * crdP C k * (1 - crdP C k) * (nU C * crdP C k - 1) * (nU C * crdP C k - 2) /
      ((nU C - 1) * (nU C - 2) * (nU C - 3)) * degSq G +
    nU C * crdP C k * (1 - crdP C k) * (nU C * crdP C k - 1) / ((nU C - 1) * (nU C - 2)) *
      (1 - (nU C * crdP C k - 2) / (nU C - 3)) * pairQ G

/-- Four clusters of two units: [one edge inside cluster `0`](goal), of effect `1`. -/
def exIn : Params (Fin 4 × Bool) where
  α := fun _ => 0
  β := fun _ => 0
  γ := fun a b => if a = (0, true) ∧ b = (0, false) then 1 else 0

/-- Four clusters of two units: [baseline `1` at one unit of cluster `0`, and one edge into it from
cluster `1`](goal), of effect `1`. -/
def exOut : Params (Fin 4 × Bool) where
  α := fun a => if a = (0, false) then 1 else 0
  β := fun _ => 0
  γ := fun a b => if a = (1, false) ∧ b = (0, false) then 1 else 0

/-- **The printed cluster display is not the variance: the squared mean.** Four clusters of two
units, two treated, `w = 1`, `v = 0`, and [one edge inside a cluster](hyp:exIn). Every `H'_ττ'` with
`τ ≠ τ'` is zero, so for [every multiple `c`](hyp:c), and hence under both readings of the pair
coefficient, [the variance of `est(1, 0)` differs from the printed formula](goal). -/
theorem paperClusterVar_mean_ne (c : ℝ) :
    (clusterCRD (U := Fin 4 × Bool) (C := Fin 4) Prod.fst 2 (by simp)).Var
        (linEst (fun _ => 1) (fun _ => 0) exIn) ≠
      paperClusterVar (Fin 4) 2
        (fun τ => ∑ i ∈ univ.filter (fun i : Fin 4 × Bool => i.1 = τ),
          coefL (fun _ => 1) (fun _ => 0) exIn i)
        (fun τ => (1 / 2) * blockSum Prod.fst (coefH (fun _ => 1) (fun _ => 0) exIn) τ τ)
        (fun τ τ' => c * clusterH Prod.fst (coefH (fun _ => 1) (fun _ => 0) exIn) τ τ') := by
  rw [Var_clusterCRD_linEst Prod.fst 2 (by simp) (by simp)]
  have hB : ∀ τ τ' : Fin 4, blockSum Prod.fst (coefH (fun _ => 1) (fun _ => 0) exIn) τ τ' =
      if τ = 0 ∧ τ' = 0 then 2 else 0 := by
    intro τ τ'
    unfold blockSum
    simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
    fin_cases τ <;> fin_cases τ' <;> simp [coefH, exIn]
    norm_num
  have hL : ∀ i, coefL (fun _ => 1) (fun _ => 0) exIn i = 0 := fun i => by simp [coefL, exIn]
  have hH : ∀ τ τ' : Fin 4,
      clusterH Prod.fst (coefH (fun _ => 1) (fun _ => 0) exIn) τ τ' = 0 := by
    intro τ τ'
    unfold clusterH
    rw [hB]
    split_ifs with h1 h2
    · rfl
    · exact absurd (h2.1.trans h2.2.symm) h1
    · rfl
  simp only [crdVarFormula, paperClusterVar, clusterL, hH, hB, hL, crdP, nU, sumL, sumL2, pairS,
    pairQ, lhSum, degSq, deg, Fin.sum_univ_four, Fintype.card_fin, Finset.sum_const_zero]
  norm_num

/-- **The printed cluster display is not the variance: the pair terms.** Four clusters of two units,
two treated, `w = 1`, `v = 0`, and [one edge between two clusters](hyp:exOut). Every `H'_ττ` is
zero. [The variance of `est(1, 0)` differs from the printed formula both when `H'_ττ' + H'_τ'τ` is
read as the cluster pair coefficient `H̃_ττ'` (`c = 1`) and when it is read as `2 H̃_ττ'` (`c =
2`)](goal).
-/
theorem paperClusterVar_pair_ne (c : ℝ) (hc : c = 1 ∨ c = 2) :
    (clusterCRD (U := Fin 4 × Bool) (C := Fin 4) Prod.fst 2 (by simp)).Var
        (linEst (fun _ => 1) (fun _ => 0) exOut) ≠
      paperClusterVar (Fin 4) 2
        (fun τ => ∑ i ∈ univ.filter (fun i : Fin 4 × Bool => i.1 = τ),
          coefL (fun _ => 1) (fun _ => 0) exOut i)
        (fun τ => (1 / 2) * blockSum Prod.fst (coefH (fun _ => 1) (fun _ => 0) exOut) τ τ)
        (fun τ τ' => c * clusterH Prod.fst (coefH (fun _ => 1) (fun _ => 0) exOut) τ τ') := by
  rw [Var_clusterCRD_linEst Prod.fst 2 (by simp) (by simp)]
  have hB : ∀ τ τ' : Fin 4, blockSum Prod.fst (coefH (fun _ => 1) (fun _ => 0) exOut) τ τ' =
      if (τ = 0 ∧ τ' = 1) ∨ (τ = 1 ∧ τ' = 0) then 1 else 0 := by
    intro τ τ'
    unfold blockSum
    simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
    fin_cases τ <;> fin_cases τ' <;> simp [coefH, exOut]
  have hL : ∀ τ : Fin 4, ∑ i ∈ univ.filter (fun i : Fin 4 × Bool => i.1 = τ),
      coefL (fun _ => 1) (fun _ => 0) exOut i = if τ = 0 then 1 else 0 := by
    intro τ
    simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
    fin_cases τ <;> simp [coefL, exOut]
  have hH : ∀ τ τ' : Fin 4,
      clusterH Prod.fst (coefH (fun _ => 1) (fun _ => 0) exOut) τ τ' =
        if (τ = 0 ∧ τ' = 1) ∨ (τ = 1 ∧ τ' = 0) then 1 else 0 := by
    intro τ τ'
    unfold clusterH
    rw [hB]
    fin_cases τ <;> fin_cases τ' <;> simp
  simp only [crdVarFormula, paperClusterVar, clusterL, hH, hB, hL, crdP, nU, sumL, sumL2, pairS,
    pairQ, lhSum, degSq, deg, Fin.sum_univ_four, Fintype.card_fin]
  rcases hc with rfl | rfl <;> simp <;> norm_num

end Cluster

end YuAiroldiBorgsChayes
