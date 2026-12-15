/-
B7 (**new**, not in Harshaw et al.): the exact variance of ERL as a quadratic form, and bounds
by the largest eigenvalue of a covariance matrix.

- `tauI_linear_eq`, `Var_erl_quad`: under linear responses,
  `τ̂ = (1/n) ∑ₖ uₖ Fₖ + const` with features `F (inl i) = xᵢ`, `F (inr i) = xᵢ²` and coefficients
  `u (inl i) = (αᵢ − βᵢ E xᵢ)/Var xᵢ`, `u (inr i) = βᵢ/Var xᵢ`. So
  `Var τ̂ = (1/n²) ∑ₖ ∑ₗ uₖ uₗ Cov(Fₖ, Fₗ)`, a quadratic form in the covariance matrix of
  `(x, x ∘ x)`. With nonzero slopes it involves fourth moments of `z`, not only `Cov(z)`.
- `Var_erl_le`: if `Var(∑ₖ vₖ Fₖ) ≤ λ ∑ₖ vₖ²` for every `v` (the feature covariance matrix has
  largest eigenvalue at most `λ`), then `Var τ̂ ≤ (λ/n²) ∑ₖ uₖ²`.
- A/A case (zero slopes, the setting of §7.1): `Var_erl_aa`:
  `Var τ̂ = (1/n²) Var(∑ᵢ (αᵢ/Var xᵢ) xᵢ)`; for bipartite exposures `Var_erl_aa_graph`:
  `Var τ̂ = (1/n²) Var(∑ⱼ gⱼ zⱼ) = (1/n²) gᵀ Cov(z) g` with `gⱼ = ∑ᵢ αᵢ wᵢⱼ / Var xᵢ`; and
  `Var_erl_aa_le`: `≤ (λ/n²) ‖g‖²` whenever `λ` bounds `Cov(z)`.
- Independent cluster design: `Var_lift_sum`: `Var(∑ⱼ gⱼ z_{C(j)}) = p(1−p) ∑_C (∑_{j∈C} gⱼ)²`;
  `Var_lift_sum_le`: `≤ p(1−p) κ ‖g‖²` when every cluster has at most `κ` diversion units
  (Cauchy–Schwarz); `Var_lift_sum_indicator`: equality for `g` the indicator of a cluster, so the
  largest eigenvalue of `Cov(z)` is exactly `p(1−p)` times the largest cluster size.
  `Var_erl_aa_cluster_le` combines them: `Var τ̂ ≤ p(1−p) κ ‖g‖² / n²` in an A/A test.
  `Var_lift_sum_eq_corrClust`: the exact A/A variance is `p(1−p)/n²` times the Corr-Clust objective
  of App. C with weights `ω_{jj'} = gⱼ gⱼ'` (which depend on the clustering through `Var xᵢ`).
-/
module

public import ExperimentLib.Core.Exposure.BipartiteCluster
public import ExperimentLib.Core.Model.BipartiteVarianceEst

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

/-- `Var(c Y + K) = c² Var Y`. -/
lemma Var_affine (P : FiniteDesign Ω) (Y : Ω → ℝ) (c K : ℝ) :
    P.Var (fun z => c * Y z + K) = c ^ 2 * P.Var Y := by
  rw [← P.Var_const_mul]
  unfold FiniteDesign.Var
  rw [P.E_add, P.E_const]
  exact P.E_congr fun z => by ring

section Quad

variable (P : FiniteDesign Ω) (X : O → Ω → ℝ) (α β : O → ℝ)

/-- The [features](goal) `F (inl i) = xᵢ` and `F (inr i) = xᵢ²`. -/
def feat : O ⊕ O → Ω → ℝ
  | Sum.inl i => X i
  | Sum.inr i => fun z => X i z ^ 2

/-- The [ERL coefficients on the features](goal): `(αᵢ − βᵢ E xᵢ)/Var xᵢ` on `xᵢ` and
`βᵢ/Var xᵢ` on `xᵢ²`. -/
noncomputable def ucoef : O ⊕ O → ℝ
  | Sum.inl i => (α i - β i * P.E (X i)) / P.Var (X i)
  | Sum.inr i => β i / P.Var (X i)

omit [Fintype O] in
/-- Under a linear response, `τ̂ᵢ = uᵢ xᵢ + u'ᵢ xᵢ² − αᵢ E xᵢ / Var xᵢ`. -/
lemma tauI_linear_eq (i : O) (z : Ω) :
    tauI P X (linY X α β) i z =
      ucoef P X α β (Sum.inl i) * feat X (Sum.inl i) z
        + ucoef P X α β (Sum.inr i) * feat X (Sum.inr i) z
        - α i * P.E (X i) / P.Var (X i) := by
  simp only [tauI, linY, ucoef, feat, div_eq_mul_inv]
  ring

/-- ERL is an affine function of the features. -/
lemma erl_linear_eq (z : Ω) :
    erl P X (linY X α β) z =
      (1 / (Fintype.card O : ℝ)) * ∑ k, ucoef P X α β k * feat X k z
        + (1 / (Fintype.card O : ℝ)) * -∑ i, α i * P.E (X i) / P.Var (X i) := by
  unfold erl
  simp_rw [tauI_linear_eq, Fintype.sum_sum_type, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- **Exact variance of ERL as a quadratic form (new).** Under linear responses,
`Var τ̂ = (1/n²) ∑ₖ ∑ₗ uₖ uₗ Cov(Fₖ, Fₗ)` over the features `(x, x ∘ x)`. -/
theorem Var_erl_quad :
    P.Var (erl P X (linY X α β)) =
      (1 / (Fintype.card O : ℝ)) ^ 2 *
        ∑ k, ∑ l, ucoef P X α β k * ucoef P X α β l * P.Cov (feat X k) (feat X l) := by
  rw [show erl P X (linY X α β) = fun z => (1 / (Fintype.card O : ℝ)) *
      (∑ k, ucoef P X α β k * feat X k z)
        + (1 / (Fintype.card O : ℝ)) * -∑ i, α i * P.E (X i) / P.Var (X i) from
      funext (erl_linear_eq P X α β),
    Var_affine P (fun z => ∑ k, ucoef P X α β k * feat X k z), P.Var_linear_comb]

/-- **Variance bound by the largest eigenvalue (new).** If the feature covariance matrix has
largest eigenvalue at most `λ` (`Var(∑ₖ vₖ Fₖ) ≤ λ ∑ₖ vₖ²` for all `v`), then
`Var τ̂ ≤ (λ/n²) ∑ₖ uₖ²`. -/
theorem Var_erl_le (lam : ℝ)
    (hlam : ∀ v : O ⊕ O → ℝ, P.Var (fun z => ∑ k, v k * feat X k z) ≤ lam * ∑ k, v k ^ 2) :
    P.Var (erl P X (linY X α β)) ≤
      (1 / (Fintype.card O : ℝ)) ^ 2 * (lam * ∑ k, ucoef P X α β k ^ 2) := by
  rw [show erl P X (linY X α β) = fun z => (1 / (Fintype.card O : ℝ)) *
      (∑ k, ucoef P X α β k * feat X k z)
        + (1 / (Fintype.card O : ℝ)) * -∑ i, α i * P.E (X i) / P.Var (X i) from
      funext (erl_linear_eq P X α β),
    Var_affine P (fun z => ∑ k, ucoef P X α β k * feat X k z)]
  exact mul_le_mul_of_nonneg_left (hlam _) (by positivity)

/-- **A/A variance (new).** With zero slopes, `Var τ̂ = (1/n²) Var(∑ᵢ (αᵢ/Var xᵢ) xᵢ)`. -/
theorem Var_erl_aa :
    P.Var (erl P X (linY X α 0)) =
      (1 / (Fintype.card O : ℝ)) ^ 2 * P.Var (fun z => ∑ i, α i / P.Var (X i) * X i z) := by
  have h : erl P X (linY X α 0) = fun z => (1 / (Fintype.card O : ℝ)) *
      (∑ i, α i / P.Var (X i) * X i z)
        + (1 / (Fintype.card O : ℝ)) * -∑ i, α i * P.E (X i) / P.Var (X i) := by
    funext z
    unfold erl
    simp only [tauI, linY, Pi.zero_apply, zero_mul, add_zero, div_eq_mul_inv]
    rw [← mul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, Var_affine]

end Quad

section Graph

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The [A/A weights on the diversion units](goal) `gⱼ = ∑ᵢ αᵢ wᵢⱼ / Var xᵢ`, for any exposures
`V` standing in for `Var xᵢ`. -/
noncomputable def BGraph.gAA (G : BGraph O D) (α V : O → ℝ) (j : D) : ℝ :=
  ∑ i, α i / V i * G.w i j

omit [DecidableEq D] in
/-- `∑ᵢ (αᵢ/Vᵢ) xᵢ = ∑ⱼ gⱼ zⱼ`. -/
lemma BGraph.sum_x_eq (G : BGraph O D) (α V : O → ℝ) (z : D → Bool) :
    ∑ i, α i / V i * G.x i z = ∑ j, G.gAA α V j * ind (z j) := by
  unfold BGraph.x BGraph.gAA
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **A/A variance in terms of the design covariance (new).** For any design on the diversion
units, `Var τ̂ = (1/n²) ∑ⱼ ∑ⱼ' gⱼ gⱼ' Cov(zⱼ, zⱼ')`. -/
theorem Var_erl_aa_graph (G : BGraph O D) (P : FiniteDesign (D → Bool)) (α : O → ℝ) :
    P.Var (erl P G.x (linY G.x α 0)) =
      (1 / (Fintype.card O : ℝ)) ^ 2 *
        ∑ j, ∑ j', G.gAA α (fun i => P.Var (G.x i)) j * G.gAA α (fun i => P.Var (G.x i)) j' *
          P.Cov (fun z => ind (z j)) (fun z => ind (z j')) := by
  rw [Var_erl_aa]
  congr 1
  rw [show (fun z => ∑ i, α i / P.Var (G.x i) * G.x i z) = fun z =>
      ∑ j, G.gAA α (fun i => P.Var (G.x i)) j * ind (z j) from
    funext fun z => G.sum_x_eq α _ z, P.Var_linear_comb]

/-- **A/A variance bound (new).** If `Cov(z)` has largest eigenvalue at most `λ`, then
`Var τ̂ ≤ (λ/n²) ‖g‖²`. -/
theorem Var_erl_aa_le (G : BGraph O D) (P : FiniteDesign (D → Bool)) (α : O → ℝ) (lam : ℝ)
    (hlam : ∀ v : D → ℝ, P.Var (fun z => ∑ j, v j * ind (z j)) ≤ lam * ∑ j, v j ^ 2) :
    P.Var (erl P G.x (linY G.x α 0)) ≤
      (1 / (Fintype.card O : ℝ)) ^ 2 *
        (lam * ∑ j, G.gAA α (fun i => P.Var (G.x i)) j ^ 2) := by
  rw [Var_erl_aa]
  rw [show (fun z => ∑ i, α i / P.Var (G.x i) * G.x i z) = fun z =>
      ∑ j, G.gAA α (fun i => P.Var (G.x i)) j * ind (z j) from
    funext fun z => G.sum_x_eq α _ z]
  exact mul_le_mul_of_nonneg_left (hlam _) (by positivity)

end Graph

section Cluster

variable {D C : Type*} [Fintype D] [Fintype C] [DecidableEq C]
variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- The [diversion units of cluster `c`](goal). -/
def members (clus : D → C) (c : C) : Finset D := univ.filter fun j => clus j = c

/-- **`Cov(z)` under the cluster design (new form).** For any `g`,
`Var(∑ⱼ gⱼ z_{C(j)}) = p(1−p) ∑_C (∑_{j∈C} gⱼ)²`. -/
theorem Var_lift_sum (clus : D → C) (g : D → ℝ) :
    (cdesign p hp0 hp1).Var (fun zc => ∑ j, g j * ind (zc (clus j))) =
      p * (1 - p) * ∑ c, (∑ j ∈ members clus c, g j) ^ 2 := by
  have h : (fun zc : C → Bool => ∑ j, g j * ind (zc (clus j))) =
      fun zc => ∑ c, (∑ j ∈ members clus c, g j) * treatInd c zc := by
    funext zc
    rw [← Finset.sum_fiberwise (s := univ) (g := clus) (f := fun j => g j * ind (zc (clus j)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
    rfl
  rw [h, FiniteDesign.Var_linear_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [Cov_treatInd]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- **The A/A variance is a Corr-Clust objective (new).**
`Var(∑ⱼ gⱼ z_{C(j)}) = p(1−p) ∑_C ∑_{j,j'∈C} gⱼ gⱼ'`. -/
theorem Var_lift_sum_eq_corrClust (clus : D → C) (g : D → ℝ) :
    (cdesign p hp0 hp1).Var (fun zc => ∑ j, g j * ind (zc (clus j))) =
      p * (1 - p) * corrClust (fun j j' => g j * g j') clus := by
  rw [Var_lift_sum]
  unfold corrClust members
  simp_rw [sq, Finset.sum_mul_sum]

/-- **Largest eigenvalue of `Cov(z)` under the cluster design, upper bound (new).** If every
cluster has at most `κ` diversion units, `Var(∑ⱼ gⱼ z_{C(j)}) ≤ p(1−p) κ ∑ⱼ gⱼ²`. -/
theorem Var_lift_sum_le (clus : D → C) (κ : ℕ) (hκ : ∀ c, (members clus c).card ≤ κ)
    (g : D → ℝ) :
    (cdesign p hp0 hp1).Var (fun zc => ∑ j, g j * ind (zc (clus j))) ≤
      p * (1 - p) * κ * ∑ j, g j ^ 2 := by
  rw [Var_lift_sum]
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  rw [mul_assoc (p * (1 - p)) (κ : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hpq
  calc ∑ c, (∑ j ∈ members clus c, g j) ^ 2
      ≤ ∑ c, ((members clus c).card * ∑ j ∈ members clus c, g j ^ 2) :=
        Finset.sum_le_sum fun c _ => sq_sum_le_card_mul_sum_sq
    _ ≤ ∑ c, (κ * ∑ j ∈ members clus c, g j ^ 2) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hκ c)
          (Finset.sum_nonneg fun j _ => sq_nonneg _)
    _ = κ * ∑ j, g j ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise (s := univ) (g := clus) (f := fun j => g j ^ 2)

/-- **The bound is attained (new).** For `g` the indicator of cluster `c₀`,
`Var(∑ⱼ gⱼ z_{C(j)}) = p(1−p) |c₀| ∑ⱼ gⱼ²`. So the largest eigenvalue of `Cov(z)` is exactly
`p(1−p)` times the largest cluster size. -/
theorem Var_lift_sum_indicator (clus : D → C) (c₀ : C) :
    (cdesign p hp0 hp1).Var
        (fun zc => ∑ j, (if clus j = c₀ then (1 : ℝ) else 0) * ind (zc (clus j))) =
      p * (1 - p) * (members clus c₀).card *
        ∑ j, (if clus j = c₀ then (1 : ℝ) else 0) ^ 2 := by
  rw [Var_lift_sum]
  have hin : ∀ c, ∑ j ∈ members clus c, (if clus j = c₀ then (1 : ℝ) else 0) =
      if c = c₀ then ((members clus c₀).card : ℝ) else 0 := by
    intro c
    split_ifs with hc
    · subst hc
      have h1 : ∀ j ∈ members clus c, (if clus j = c then (1 : ℝ) else 0) = 1 :=
        fun j hj => if_pos (Finset.mem_filter.1 hj).2
      rw [Finset.sum_congr rfl h1]
      simp
    · exact Finset.sum_eq_zero fun j hj => if_neg (by rw [(Finset.mem_filter.1 hj).2]; exact hc)
  have hsq : ∑ j, (if clus j = c₀ then (1 : ℝ) else 0) ^ 2 = (members clus c₀).card := by
    simp [members]
  simp_rw [hin, hsq]
  simp only [ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **A/A variance under the independent cluster design (new).** With zero slopes and clusters of
at most `κ` diversion units, `Var τ̂ ≤ p(1−p) κ ‖g‖² / n²`, `gⱼ = ∑ᵢ αᵢ wᵢⱼ / Var xᵢ`. -/
theorem Var_erl_aa_cluster_le (G : BGraph O D) (clus : D → C) (α : O → ℝ) (κ : ℕ)
    (hκ : ∀ c, (members clus c).card ≤ κ) :
    (cdesign p hp0 hp1).Var (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α 0)) ≤
      (1 / (Fintype.card O : ℝ)) ^ 2 * (p * (1 - p) * κ *
        ∑ j, G.gAA α (fun i => (cdesign p hp0 hp1).Var (G.xc clus i)) j ^ 2) := by
  rw [Var_erl_aa]
  rw [show (fun zc => ∑ i, α i / (cdesign p hp0 hp1).Var (G.xc clus i) * G.xc clus i zc) =
      fun zc => ∑ j, G.gAA α (fun i => (cdesign p hp0 hp1).Var (G.xc clus i)) j *
        ind (zc (clus j)) from
    funext fun zc => G.sum_x_eq α _ (fun j => zc (clus j))]
  exact mul_le_mul_of_nonneg_left (Var_lift_sum_le p hp0 hp1 clus κ hκ _) (by positivity)

end Cluster

end Bipartite
