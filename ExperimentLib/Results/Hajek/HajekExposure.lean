/-
M23b: Hájek's ratio bias under linear exposure (`docs/notes/hajek-ratio-bias.md`, "Linear
exposure"; `clustersel.hajek.hajek_bias_leading_term_linear_exposure`).

**Model.** `linearOutcomeW a α τ φ₁ φ₀`: `Yᵢ = αᵢ + τᵢ Dᵢ + φ₁ Dᵢ sᵢ + φ₀ (1 − Dᵢ) sᵢ` with
`sᵢ = ∑ⱼ a_{ij} Dⱼ` for any weights `a` (directed, weighted, self-loops, isolated units), as in
the Python. The library's `linearOutcome G` is the case `a = G.shareW` (row-normalized
adjacency) with a constant direct effect (`linearOutcome_eq_linearOutcomeW`).

**Closed form** (`lead_linearOutcomeW`, `lead_linearOutcome`). Under Bernoulli(`p`) cluster
randomization the treated and control totals are polynomials of degree two in the centered
coins `εₖ = Wₖ − p`: `A₁ = μ_{A₁} + ∑ᵢ lin1ᵢ eᵢ + ∑_{c(i) ≠ c(j)} φ₁ a_{ij} eᵢ eⱼ` with
`eᵢ = Dᵢ − p` (`armTot1_expo`; `armTot0_expo` for `A₀`). Hence `E A_d` and `Cov(A_d, B₁)` are
exactly the Python's `mu_a1`, `mu_a0`, `c1`, `c0` (`E_armTot1_expo`, `cov_armTot1_expo`, …), and the
leading term `L₁ − L₀` of `hajek_dim_bias` is `hajekLeadExpo`, the Python formula. The Python is
confirmed, for general weights.

**Remainder** (`hajek_dim_lead_le_expo`, `hajek_dim_lead_le_div_K_sq_expo`). The third-order
expansion `E_ratio_eq3` needs `E[(u − Rv)(v − E v)²]` and `E[(u − Rv)(v − E v)³]`; the quadratic
part of `u − Rv` contributes `2σ⁴ ∑_{c(i) ≠ c(j)} q_{ij} n_{c(i)} n_{c(j)}` and
`3σ²κ₃ ∑ q_{ij} n_{c(i)} n_{c(j)} (n_{c(i)} + n_{c(j)})` (`E_quadU_mul_sq`, `E_quadU_mul_cube`,
from `E_quadSum_mul_sq`, `E_quadSum_mul_cube` by induction on the clusters). Bounding by ℓ¹ norms
of the weights (`abs_E_ratio_sub_lead_le_quad`) handles cross-cluster in-weights that are not
bounded per unit (hubs): their total is at most `n`. With `|αᵢ|, |τᵢ|, |φ₁|, |φ₀| ≤ M`, absolute
row sums of `a` at most one and clusters of at most `s` units,

  `|E[DIM | both arms] − E τ̂_HT − hajekLeadExpo| ≤ expoConst p M s / K'² + 3M q + 6M q/(1 − q)`,

so the remainder stays `O(1/K²)` under interference, while `|hajekLeadExpo| = O(1/n)`
(`abs_hajekLeadExpo_le`). For the library's model, `E τ̂_HT = GATE − (φ₁(1 − p) + φ₀ p) b_n`
(`bias_linearOutcome`), giving `hajek_dim_linearOutcome_le_div_K_sq`.
-/
module

public import ExperimentLib.Results.Hajek.HajekLeading
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE abs_E_le_E)

namespace ExperimentLib

/-! ### Quadratic forms in independent centered coins -/

section Quad

variable {C : Type*} [Fintype C] [DecidableEq C] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- The [off-diagonal sum](goal) `∑_{k ≠ l ∈ T} F k l` of [a function of pairs](hyp:F) over [a
set](hyp:T). -/
noncomputable def offSum (F : C → C → ℝ) (T : Finset C) : ℝ :=
  ∑ k ∈ T, ∑ l ∈ T, if k = l then 0 else F k l

omit [Fintype C] in
lemma offSum_insert (F : C → C → ℝ) (T : Finset C) (c : C) (hc : c ∉ T) :
    offSum F (insert c T) = offSum F T + ∑ l ∈ T, (F c l + F l c) := by
  unfold offSum
  rw [Finset.sum_insert hc, Finset.sum_insert hc, if_pos rfl, zero_add]
  have h1 : ∀ k ∈ T, ∑ l ∈ insert c T, (if k = l then 0 else F k l)
      = F k c + ∑ l ∈ T, (if k = l then 0 else F k l) := fun k hk => by
    rw [Finset.sum_insert hc, if_neg (fun (h : k = c) => hc (h ▸ hk))]
  have h2 : ∑ l ∈ T, (if c = l then 0 else F c l) = ∑ l ∈ T, F c l :=
    Finset.sum_congr rfl fun l hl => if_neg (fun (h : c = l) => hc (h ▸ hl))
  rw [Finset.sum_congr rfl h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- The [quadratic form](goal) `∑_{k ≠ l ∈ T} Q_{kl} ε_k ε_l` in the centered coins of [a set of
clusters](hyp:T), with [coefficients `Q`](hyp:Q). -/
noncomputable def quadSum (Q : C → C → ℝ) (T : Finset C) (z : C → Bool) : ℝ :=
  offSum (fun k l => Q k l * cen p k z * cen p l z) T

omit [Fintype C] in
lemma quadSum_insert (Q : C → C → ℝ) (T : Finset C) (c : C) (hc : c ∉ T) (z : C → Bool) :
    quadSum p Q (insert c T) z
      = quadSum p Q T z + coinSum p (fun l => Q c l + Q l c) T z * cen p c z := by
  unfold quadSum coinSum
  rw [offSum_insert _ T c hc, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

omit [Fintype C] in
lemma quadSum_dep (Q : C → C → ℝ) (T : Finset C) (w w' : C → Bool)
    (h : ∀ x ∈ T, w x = w' x) : quadSum p Q T w = quadSum p Q T w' := by
  unfold quadSum offSum
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
  simp [cen, treatInd, h k hk, h l hl]

/-- [`E[∑_{k ≠ l} Q_{kl} εₖ εₗ] = 0`](goal). -/
theorem E_quadSum (Q : C → C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (quadSum p Q T) = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [show quadSum p Q ∅ = fun _ => 0 from funext fun z => by simp [quadSum, offSum]]
    simp
  | insert c T hc ih =>
    have e : quadSum p Q (insert c T) = fun z =>
        quadSum p Q T z + coinSum p (fun l => Q c l + Q l c) T z * cen p c z
        + (fun _ => (0 : ℝ)) z * cen p c z ^ 2 + (fun _ => (0 : ℝ)) z * cen p c z ^ 3
        + (fun _ => (0 : ℝ)) z * cen p c z ^ 4 := by
      funext z; rw [quadSum_insert p Q T c hc]; ring
    rw [e, E_poly_coord p hp0 hp1 T c hc _ _ _ _ _
      (fun w w' h => coinSum_dep p _ T w w' h) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl), ih, cmom_one]
    simp

/-- [`E[(∑_{k ≠ l} Q_{kl} εₖ εₗ)(∑ bₖ εₖ)] = 0`](goal). -/
theorem E_quadSum_mul (Q : C → C → ℝ) (b : C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => quadSum p Q T z * coinSum p b T z) = 0 := by
  induction T using Finset.induction_on with
  | empty => simp [quadSum, offSum]
  | insert c T hc ih =>
    have e : (fun z => quadSum p Q (insert c T) z * coinSum p b (insert c T) z) = fun z =>
        quadSum p Q T z * coinSum p b T z
        + (b c * quadSum p Q T z
          + coinSum p (fun l => Q c l + Q l c) T z * coinSum p b T z) * cen p c z
        + (b c * coinSum p (fun l => Q c l + Q l c) T z) * cen p c z ^ 2
        + (fun _ => (0 : ℝ)) z * cen p c z ^ 3 + (fun _ => (0 : ℝ)) z * cen p c z ^ 4 := by
      funext z; rw [quadSum_insert p Q T c hc, coinSum_insert p b T c hc]; ring
    rw [e, E_poly_coord p hp0 hp1 T c hc _ _ _ _ _
      (fun w w' h => by simp only [quadSum_dep p Q T w w' h, coinSum_dep p _ T w w' h])
      (fun w w' h => by simp only [coinSum_dep p _ T w w' h])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl), ih, cmom_one]
    simp only [FiniteDesign.E_const_mul, E_coinSum p hp0 hp1, FiniteDesign.E_const]
    ring

/-- [`E[(∑_{k ≠ l} Q_{kl} εₖ εₗ)(∑ bₖ εₖ)²] = 2σ⁴ ∑_{k ≠ l} Q_{kl} bₖ bₗ`](goal), `σ² = p(1 − p)`.
-/ theorem E_quadSum_mul_sq (Q : C → C → ℝ) (b : C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => quadSum p Q T z * coinSum p b T z ^ 2)
      = 2 * (p * (1 - p)) ^ 2 * offSum (fun k l => Q k l * b k * b l) T := by
  induction T using Finset.induction_on with
  | empty => simp [quadSum, offSum]
  | insert c T hc ih =>
    have e : (fun z => quadSum p Q (insert c T) z * coinSum p b (insert c T) z ^ 2) = fun z =>
        quadSum p Q T z * coinSum p b T z ^ 2
        + (2 * b c * (quadSum p Q T z * coinSum p b T z)
          + coinSum p (fun l => Q c l + Q l c) T z * coinSum p b T z ^ 2) * cen p c z
        + (b c ^ 2 * quadSum p Q T z
          + 2 * b c * (coinSum p (fun l => Q c l + Q l c) T z * coinSum p b T z)) * cen p c z ^ 2
        + (b c ^ 2 * coinSum p (fun l => Q c l + Q l c) T z) * cen p c z ^ 3
        + (fun _ => (0 : ℝ)) z * cen p c z ^ 4 := by
      funext z; rw [quadSum_insert p Q T c hc, coinSum_insert p b T c hc]; ring
    rw [e, E_poly_coord p hp0 hp1 T c hc _ _ _ _ _
      (fun w w' h => by simp only [quadSum_dep p Q T w w' h, coinSum_dep p _ T w w' h])
      (fun w w' h => by simp only [quadSum_dep p Q T w w' h, coinSum_dep p _ T w w' h])
      (fun w w' h => by simp only [coinSum_dep p _ T w w' h])
      (fun _ _ _ => rfl), ih, cmom_one, cmom_two, offSum_insert _ T c hc]
    simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, E_coinSum p hp0 hp1,
      E_quadSum p hp0 hp1, E_quadSum_mul p hp0 hp1, E_coinSum_mul p hp0 hp1,
      FiniteDesign.E_const]
    have key : ∑ l ∈ T, (Q c l * b c * b l + Q l c * b l * b c)
        = b c * ∑ l ∈ T, (Q c l + Q l c) * b l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [key]
    ring

/-- [`E[(∑_{k ≠ l} Q_{kl} εₖ εₗ)(∑ bₖ εₖ)³] = 3σ²κ₃ ∑_{k ≠ l} Q_{kl} bₖ bₗ (bₖ + bₗ)`](goal), with
`σ² = p(1 − p)` and `κ₃ = σ²(1 − 2p)`. -/
theorem E_quadSum_mul_cube (Q : C → C → ℝ) (b : C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => quadSum p Q T z * coinSum p b T z ^ 3)
      = 3 * (p * (1 - p)) ^ 2 * (1 - 2 * p)
        * offSum (fun k l => Q k l * b k * b l * (b k + b l)) T := by
  induction T using Finset.induction_on with
  | empty => simp [quadSum, offSum]
  | insert c T hc ih =>
    have e : (fun z => quadSum p Q (insert c T) z * coinSum p b (insert c T) z ^ 3) = fun z =>
        quadSum p Q T z * coinSum p b T z ^ 3
        + (3 * b c * (quadSum p Q T z * coinSum p b T z ^ 2)
          + coinSum p (fun l => Q c l + Q l c) T z * coinSum p b T z ^ 3) * cen p c z
        + (3 * b c ^ 2 * (quadSum p Q T z * coinSum p b T z)
          + 3 * b c * (coinSum p (fun l => Q c l + Q l c) T z * coinSum p b T z ^ 2))
          * cen p c z ^ 2
        + (b c ^ 3 * quadSum p Q T z
          + 3 * b c ^ 2 * (coinSum p (fun l => Q c l + Q l c) T z * coinSum p b T z))
          * cen p c z ^ 3
        + (b c ^ 3 * coinSum p (fun l => Q c l + Q l c) T z) * cen p c z ^ 4 := by
      funext z; rw [quadSum_insert p Q T c hc, coinSum_insert p b T c hc]; ring
    rw [e, E_poly_coord p hp0 hp1 T c hc _ _ _ _ _
      (fun w w' h => by simp only [quadSum_dep p Q T w w' h, coinSum_dep p _ T w w' h])
      (fun w w' h => by simp only [quadSum_dep p Q T w w' h, coinSum_dep p _ T w w' h])
      (fun w w' h => by simp only [quadSum_dep p Q T w w' h, coinSum_dep p _ T w w' h])
      (fun w w' h => by simp only [coinSum_dep p _ T w w' h]), ih, cmom_one, cmom_two,
      cmom_three, offSum_insert _ T c hc]
    simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, E_coinSum p hp0 hp1,
      E_quadSum p hp0 hp1, E_quadSum_mul p hp0 hp1, E_coinSum_mul p hp0 hp1,
      E_coinSum_mul_sq p hp0 hp1]
    have key : ∑ l ∈ T, (Q c l * b c * b l * (b c + b l) + Q l c * b l * b c * (b l + b c))
        = b c * ∑ l ∈ T, (Q c l + Q l c) * b l ^ 2 + b c ^ 2 * ∑ l ∈ T, (Q c l + Q l c) * b l := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [key]
    ring

end Quad

/-! ### Unit-level linear and quadratic forms -/

section Units

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- The [cluster aggregate](goal) `Q_{kl} = ∑_{c(i) = k, c(j) = l} q_{ij}` of [unit-pair
weights](hyp:q) under [a clustering](hyp:clus). -/
noncomputable def pairAgg (q : U → U → ℝ) (k l : C) : ℝ :=
  ∑ i, ∑ j, if (clus i, clus j) = (k, l) then q i j else 0

omit [DecidableEq U] in
lemma sum_pairAgg_mul (q : U → U → ℝ) (f : C → C → ℝ) :
    ∑ k, ∑ l, pairAgg clus q k l * f k l = ∑ i, ∑ j, q i j * f (clus i) (clus j) := by
  have h : ∀ k l, pairAgg clus q k l * f k l = ∑ y : U × U,
      if (clus y.1, clus y.2) = (k, l) then q y.1 y.2 * f (clus y.1) (clus y.2) else 0 := by
    intro k l
    unfold pairAgg
    rw [← Fintype.sum_prod_type' (f := fun i j => if (clus i, clus j) = (k, l) then q i j else 0),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [(Prod.mk.inj hy).1, (Prod.mk.inj hy).2]
    · rw [zero_mul]
  simp only [h]
  rw [← Fintype.sum_prod_type' (f := fun k l => ∑ y : U × U,
      if (clus y.1, clus y.2) = (k, l) then q y.1 y.2 * f (clus y.1) (clus y.2) else 0),
    Finset.sum_comm, ← Fintype.sum_prod_type' (f := fun i j => q i j * f (clus i) (clus j))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

omit [DecidableEq U] in
/-- An [off-diagonal sum of aggregated pair weights](goal) is a unit-pair sum over pairs in
different clusters. -/
lemma offSum_pairAgg (q : U → U → ℝ) (g : C → C → ℝ) :
    offSum (fun k l => pairAgg clus q k l * g k l) univ
      = ∑ i, ∑ j, q i j * (if clus i = clus j then 0 else g (clus i) (clus j)) := by
  rw [← sum_pairAgg_mul clus q (fun k l => if k = l then 0 else g k l)]
  unfold offSum
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by split_ifs <;> simp

/-- The [quadratic form](goal) `∑_{i,j: c(i) ≠ c(j)} q_{ij} (Dᵢ − p)(Dⱼ − p)` of [unit-pair
weights](hyp:q) in the centered treatment indicators. -/
noncomputable def quadU (q : U → U → ℝ) (z : C → Bool) : ℝ :=
  ∑ i, ∑ j, q i j * (if clus i = clus j then 0 else cen p (clus i) z * cen p (clus j) z)

omit [DecidableEq U] in
lemma quadU_eq (q : U → U → ℝ) (z : C → Bool) :
    quadU clus p q z = quadSum p (pairAgg clus q) univ z := by
  unfold quadU quadSum
  rw [show (fun k l => pairAgg clus q k l * cen p k z * cen p l z)
      = fun k l => pairAgg clus q k l * (cen p k z * cen p l z) from
    funext fun k => funext fun l => by ring, offSum_pairAgg]

omit [DecidableEq U] in
lemma sum_clusterTotal_mul (b : U → ℝ) (f : C → ℝ) :
    ∑ c, clusterTotal clus b c * f c = ∑ i, b i * f (clus i) := by
  unfold clusterTotal
  simp only [Finset.sum_mul]
  rw [← Finset.sum_fiberwise univ clus (fun i => b i * f (clus i))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

omit [DecidableEq U] in
/-- [`E[∑ q_{ij} eᵢ eⱼ] = 0`](goal) over pairs in different clusters. -/
theorem E_quadU (q : U → U → ℝ) : (design (C := C) p hp0.le hp1.le).E (quadU clus p q) = 0 := by
  rw [show quadU clus p q = quadSum p (pairAgg clus q) univ from funext (quadU_eq clus p q)]
  exact E_quadSum p hp0 hp1 _ _

omit [DecidableEq U] in
theorem E_quadU_mul (q : U → U → ℝ) (b : C → ℝ) :
    (design (C := C) p hp0.le hp1.le).E (fun z => quadU clus p q z * coinSum p b univ z) = 0 := by
  simp only [quadU_eq]
  exact E_quadSum_mul p hp0 hp1 _ _ _

omit [DecidableEq U] in
/-- [`E[(∑ q_{ij} eᵢ eⱼ) Y²] = 2σ⁴ ∑_{c(i) ≠ c(j)} q_{ij} b_{c(i)} b_{c(j)}`](goal) for
`Y = ∑ₖ bₖ εₖ`. -/
theorem E_quadU_mul_sq (q : U → U → ℝ) (b : C → ℝ) :
    (design (C := C) p hp0.le hp1.le).E (fun z => quadU clus p q z * coinSum p b univ z ^ 2)
      = 2 * (p * (1 - p)) ^ 2
        * ∑ i, ∑ j, q i j * (if clus i = clus j then 0 else b (clus i) * b (clus j)) := by
  simp only [quadU_eq]
  rw [E_quadSum_mul_sq p hp0 hp1, show (fun k l => pairAgg clus q k l * b k * b l)
      = fun k l => pairAgg clus q k l * (b k * b l) from
    funext fun k => funext fun l => by ring, offSum_pairAgg]

omit [DecidableEq U] in
/-- [`E[(∑ q_{ij} eᵢ eⱼ) Y³] = 3σ²κ₃ ∑_{c(i) ≠ c(j)} q_{ij} b_{c(i)} b_{c(j)} (b_{c(i)} +
b_{c(j)})`](goal). -/
theorem E_quadU_mul_cube (q : U → U → ℝ) (b : C → ℝ) :
    (design (C := C) p hp0.le hp1.le).E (fun z => quadU clus p q z * coinSum p b univ z ^ 3)
      = 3 * (p * (1 - p)) ^ 2 * (1 - 2 * p) * ∑ i, ∑ j, q i j
          * (if clus i = clus j then 0 else b (clus i) * b (clus j)
          * (b (clus i) + b (clus j))) := by
  simp only [quadU_eq]
  rw [E_quadSum_mul_cube p hp0 hp1, show (fun k l => pairAgg clus q k l * b k * b l * (b k + b l))
      = fun k l => pairAgg clus q k l * (b k * b l * (b k + b l)) from
    funext fun k => funext fun l => by ring, offSum_pairAgg]

end Units

/-! ### One arm whose residual is linear plus quadratic in the coins -/

section ArmBound

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] in
lemma abs_sum_mul_le (w v : U → ℝ) (V : ℝ) (hv : ∀ i, |v i| ≤ V) :
    |∑ i, w i * v i| ≤ V * ∑ i, |w i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm V]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

omit [DecidableEq U] in
lemma abs_sum_sum_mul_le (w v : U → U → ℝ) (V : ℝ) (hv : ∀ i j, |v i j| ≤ V) :
    |∑ i, ∑ j, w i j * v i j| ≤ V * ∑ i, ∑ j, |w i j| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact abs_sum_mul_le (w i) (v i) V (hv i)

/-- The [third-order remainder bound of one arm](goal) whose residual `u − R v` has linear unit
weights of ℓ¹ norm [`Bn`](hyp:Bn) and pair weights of ℓ¹ norm [`Qn`](hyp:Qn): with `σ² =`
[`σ2`](hyp:σ2), [arm mean `E v`](hyp:Ev), [cluster size bound `s`](hyp:s), [`|r − R| ≤
c`](hyp:c) and `S_k = ∑ₖ nₖᵏ` ([`S2`, `S4`](hyp:S2,S4)),
`(σ² s² Bn + 2σ⁴ s² Qn)/(E v)³ + (σ² s³ Bn + 3σ⁴ s Bn S₂ + 6σ⁴ s³ Qn)/(E v)⁴
+ c (σ² S₄ + 3σ⁴ S₂²)/(E v)⁴`. -/
noncomputable def quadArmRem (σ2 Ev s Bn Qn c S2 S4 : ℝ) : ℝ :=
  (σ2 * s ^ 2 * Bn + 2 * σ2 ^ 2 * s ^ 2 * Qn) / Ev ^ 3
    + (σ2 * s ^ 3 * Bn + 3 * σ2 ^ 2 * s * Bn * S2 + 6 * σ2 ^ 2 * s ^ 3 * Qn) / Ev ^ 4
    + c * (σ2 * S4 + 3 * σ2 ^ 2 * S2 ^ 2) / Ev ^ 4

omit [DecidableEq U] in
/-- **One arm, third order, with a quadratic residual.** Under Bernoulli(`p`) cluster
randomization, let [`r v = u`](hyp:hr) with [`E v > 0`](hyp:hv), [`v − E v = ±∑ₖ nₖ εₖ`](hyp:hvY)
([`ζ² = 1`](hyp:hζ)), and [`u − R v = ∑ᵢ bᵢ eᵢ + ∑_{c(i) ≠ c(j)} q_{ij} eᵢ eⱼ`](hyp:hu) with
`eᵢ = Dᵢ − p`, `R = E u/E v`. If [`|r − R| ≤ c`](hyp:hc) and [clusters have at most `s`
units](hyp:hs,hs0), then [`|E r − R − L|` is at most `quadArmRem` with `Bn = ∑ᵢ |bᵢ|`, `Qn =
∑ᵢⱼ |q_{ij}|`](goal). -/
theorem abs_E_ratio_sub_lead_le_quad (u v r : (C → Bool) → ℝ) (hr : ∀ z, r z * v z = u z)
    (hv : 0 < (design (C := C) p hp0.le hp1.le).E v) (ζ : ℝ) (hζ : ζ ^ 2 = 1)
    (hvY : ∀ z, v z - (design (C := C) p hp0.le hp1.le).E v
      = ζ * coinSum p (fun k => (clusterSize clus k : ℝ)) univ z)
    (b : U → ℝ) (q : U → U → ℝ)
    (hu : ∀ z, u z - (design (C := C) p hp0.le hp1.le).E u
        / (design (C := C) p hp0.le hp1.le).E v * v z
      = coinSum p (clusterTotal clus b) univ z + quadU clus p q z)
    (c : ℝ) (hc : ∀ z, |r z - (design (C := C) p hp0.le hp1.le).E u
      / (design (C := C) p hp0.le hp1.le).E v| ≤ c)
    (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ k, (clusterSize clus k : ℝ) ≤ s) :
    |(design (C := C) p hp0.le hp1.le).E r
        - (design (C := C) p hp0.le hp1.le).E u / (design (C := C) p hp0.le hp1.le).E v
        - ratioLead (design (C := C) p hp0.le hp1.le) u v|
      ≤ quadArmRem (p * (1 - p)) ((design (C := C) p hp0.le hp1.le).E v) s (∑ i, |b i|)
          (∑ i, ∑ j, |q i j|) c (∑ k, (clusterSize clus k : ℝ) ^ 2)
          (∑ k, (clusterSize clus k : ℝ) ^ 4) := by
  set D := design (C := C) p hp0.le hp1.le
  set nn : C → ℝ := fun k => (clusterSize clus k : ℝ)
  set R := D.E u / D.E v
  have hσ := sigma2_pos p hp0 hp1
  have hσ4 := sigma2_le p
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc fun _ => true)
  have hbound := abs_E_ratio_sub_lead_le3 D u v r hv hr c hc
  have hnn : ∀ k, 0 ≤ nn k := fun k => Nat.cast_nonneg _
  have hζ3 : ζ ^ 3 = ζ := by rw [pow_succ, hζ, one_mul]
  have hζ4 : ζ ^ 4 = 1 := by rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, hζ, one_pow]
  have e3 : (fun z => (u z - R * v z) * (v z - D.E v) ^ 2)
      = fun z => coinSum p (clusterTotal clus b) univ z * coinSum p nn univ z ^ 2
          + quadU clus p q z * coinSum p nn univ z ^ 2 := by
    funext z; rw [hu z, hvY z, mul_pow, hζ]; ring
  have e4 : (fun z => (u z - R * v z) * (v z - D.E v) ^ 3)
      = fun z => ζ * (coinSum p (clusterTotal clus b) univ z * coinSum p nn univ z ^ 3
          + quadU clus p q z * coinSum p nn univ z ^ 3) := by
    funext z; rw [hu z, hvY z, mul_pow, hζ3]; ring
  have e5 : (fun z => (v z - D.E v) ^ 4) = fun z => coinSum p nn univ z ^ 4 := by
    funext z; rw [hvY z, mul_pow, hζ4, one_mul]
  rw [e3, e4, e5, FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_add,
    E_coinSum_mul_sq p hp0 hp1, E_quadU_mul_sq clus p hp0 hp1, E_coinSum_mul_cube p hp0 hp1,
    E_quadU_mul_cube clus p hp0 hp1] at hbound
  have a2 : ∑ k, clusterTotal clus b k * nn k ^ 2 = ∑ i, b i * nn (clus i) ^ 2 :=
    sum_clusterTotal_mul clus b _
  have a3 : ∑ k, clusterTotal clus b k * nn k ^ 3 = ∑ i, b i * nn (clus i) ^ 3 :=
    sum_clusterTotal_mul clus b _
  have a1 : ∑ k, clusterTotal clus b k * nn k = ∑ i, b i * nn (clus i) :=
    sum_clusterTotal_mul clus b _
  rw [a2, a3, a1] at hbound
  set Bn := ∑ i, |b i|
  set Qn := ∑ i, ∑ j, |q i j|
  have hBn : 0 ≤ Bn := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hQn : 0 ≤ Qn := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hS2 : 0 ≤ ∑ k, nn k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hns : ∀ k, |nn k| ≤ s := fun k => by rw [abs_of_nonneg (hnn k)]; exact hs k
  have p2 : ∀ i, |nn (clus i) ^ 2| ≤ s ^ 2 := fun i => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hns _) 2
  have p3 : ∀ i, |nn (clus i) ^ 3| ≤ s ^ 3 := fun i => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hns _) 3
  have q2 : ∀ i j, |(if clus i = clus j then 0 else nn (clus i) * nn (clus j))| ≤ s ^ 2 :=
    fun i j => by
      split_ifs
      · rw [abs_zero]; positivity
      · rw [abs_mul, sq]; exact mul_le_mul (hns _) (hns _) (abs_nonneg _) hs0
  have q3 : ∀ i j, |(if clus i = clus j then 0
      else nn (clus i) * nn (clus j) * (nn (clus i) + nn (clus j)))| ≤ 2 * s ^ 3 := fun i j => by
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_of_nonneg (by have := hnn (clus i); have := hnn (clus j); positivity)]
      have hi := hs (clus i); have hj := hs (clus j)
      have := hnn (clus i); have := hnn (clus j)
      have h1 : nn (clus i) * nn (clus j) ≤ s * s := mul_le_mul hi hj (hnn _) hs0
      have h2 : nn (clus i) + nn (clus j) ≤ 2 * s := by linarith
      calc _ ≤ s * s * (2 * s) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * s ^ 3 := by ring
  have k3 : |p * (1 - p) * (1 - 2 * p)| ≤ p * (1 - p) := by
    rw [abs_mul, abs_of_pos hσ]
    exact mul_le_of_le_one_right hσ.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have k4 : |p * (1 - p) * (1 - 6 * (p * (1 - p)))| ≤ p * (1 - p) := by
    rw [abs_mul, abs_of_pos hσ]
    exact mul_le_of_le_one_right hσ.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have k33 : |3 * (p * (1 - p)) ^ 2 * (1 - 2 * p)| ≤ 3 * (p * (1 - p)) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * (p * (1 - p)) ^ 2)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hζa : |ζ| = 1 := by
    have : |ζ| ^ 2 = 1 := by rw [sq_abs, hζ]
    nlinarith [abs_nonneg ζ]
  have B2 := abs_sum_mul_le b (fun i => nn (clus i) ^ 2) (s ^ 2) p2
  have B3 := abs_sum_mul_le b (fun i => nn (clus i) ^ 3) (s ^ 3) p3
  have B1 := abs_sum_mul_le b (fun i => nn (clus i)) s (fun i => hns _)
  have Q2 := abs_sum_sum_mul_le q _ (s ^ 2) q2
  have Q3 := abs_sum_sum_mul_le q _ (2 * s ^ 3) q3
  have t3 : |p * (1 - p) * (1 - 2 * p) * ∑ i, b i * nn (clus i) ^ 2
      + 2 * (p * (1 - p)) ^ 2
        * ∑ i, ∑ j, q i j * (if clus i = clus j then 0 else nn (clus i) * nn (clus j))|
      ≤ p * (1 - p) * s ^ 2 * Bn + 2 * (p * (1 - p)) ^ 2 * s ^ 2 * Qn := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (2 * (p * (1 - p)) ^ 2), abs_of_pos (by positivity :
      (0 : ℝ) < 2 * (p * (1 - p)) ^ 2)]
    have := mul_le_mul k3 B2 (abs_nonneg _) hσ.le
    have := mul_le_mul_of_nonneg_left Q2 (by positivity : (0 : ℝ) ≤ 2 * (p * (1 - p)) ^ 2)
    nlinarith
  have t4 : |ζ * (p * (1 - p) * (1 - 6 * (p * (1 - p))) * ∑ i, b i * nn (clus i) ^ 3
        + 3 * (p * (1 - p)) ^ 2 * (∑ i, b i * nn (clus i)) * ∑ c, nn c ^ 2
        + 3 * (p * (1 - p)) ^ 2 * (1 - 2 * p) * ∑ i, ∑ j, q i j
          * (if clus i = clus j then 0
            else nn (clus i) * nn (clus j) * (nn (clus i) + nn (clus j))))|
      ≤ p * (1 - p) * s ^ 3 * Bn + 3 * (p * (1 - p)) ^ 2 * s * Bn * ∑ c, nn c ^ 2
        + 6 * (p * (1 - p)) ^ 2 * s ^ 3 * Qn := by
    rw [abs_mul, hζa, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      have := mul_le_mul k4 B3 (abs_nonneg _) hσ.le
      linarith
    · rw [abs_mul, abs_mul, abs_of_nonneg hS2, abs_of_pos (by positivity :
        (0 : ℝ) < 3 * (p * (1 - p)) ^ 2)]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B1 (by positivity :
        (0 : ℝ) ≤ 3 * (p * (1 - p)) ^ 2)) hS2
      linarith
    · rw [abs_mul]
      have := mul_le_mul k33 Q3 (abs_nonneg _) (by positivity)
      linarith
  have t5 := E_coinSum_pow_four_le p hp0 hp1 nn hnn
  have hd3 : 0 < D.E v ^ 3 := by positivity
  have hd4 : 0 < D.E v ^ 4 := by positivity
  refine hbound.trans ?_
  unfold quadArmRem
  have := div_le_div_of_nonneg_right t3 hd3.le
  have := div_le_div_of_nonneg_right t4 hd4.le
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t5 hc0) hd4.le
  linarith

end ArmBound

/-! ### The linear exposure model with general weights -/

section Model

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- For [unit-pair weights `a`](hyp:a), [a unit](hyp:i) and [a unit-level assignment](hyp:d), the
[weighted treated share](goal) `sᵢ = ∑ⱼ a_{ij} Dⱼ` (directed, weighted, self-loops allowed). -/
noncomputable def expoShare (a : U → U → ℝ) (i : U) (d : U → Bool) : ℝ :=
  ∑ j, a i j * (if d j then 1 else 0)

/-- The [linear exposure model with weights](goal) of `clustersel.hajek`:
`Yᵢ = αᵢ + τᵢ Dᵢ + φ₁ Dᵢ sᵢ + φ₀ (1 − Dᵢ) sᵢ` with `sᵢ = ∑ⱼ a_{ij} Dⱼ`, for [weights](hyp:a),
[baselines](hyp:α), [direct effects](hyp:τ) and [spillover coefficients](hyp:φ₁,φ₀). -/
noncomputable def linearOutcomeW (a : U → U → ℝ) (α τ : U → ℝ) (φ₁ φ₀ : ℝ) :
    U → (U → Bool) → ℝ := fun i d =>
  let D : ℝ := if d i then 1 else 0
  α i + τ i * D + φ₁ * D * expoShare a i d + φ₀ * (1 - D) * expoShare a i d

/-- The [row-normalized weights](goal) `a_{ij} = 1{j ∈ N i}/max(1, |N i|)` of [a graph](hyp:G),
for which `expoShare` is `treatedShare`. -/
noncomputable def Graph.shareW (G : Graph U) (i j : U) : ℝ :=
  if j ∈ G.N i then 1 / G.degC i else 0

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma unitTreatInd_mul_self {clus : U → C} (i : U) (z : C → Bool) :
    unitTreatInd clus i z * unitTreatInd clus i z = unitTreatInd clus i z := by
  rcases unitTreatInd_cases clus i z with h | h <;> rw [h] <;> norm_num

lemma treatedShare_eq_expoShare (G : Graph U) (i : U) (d : U → Bool) :
    treatedShare G i d = expoShare G.shareW i d := by
  unfold treatedShare expoShare Graph.shareW
  simp only [ite_mul, zero_mul]
  rw [Fintype.sum_ite_mem, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The library's linear exposure model is a special case**: `linearOutcome` is `linearOutcomeW`
with [the graph's row-normalized weights](goal) and a constant direct effect. -/
theorem linearOutcome_eq_linearOutcomeW (G : Graph U) (α : U → ℝ) (τd φ₁ φ₀ : ℝ) :
    linearOutcome G α τd φ₁ φ₀ = linearOutcomeW G.shareW α (fun _ => τd) φ₁ φ₀ := by
  funext i d
  simp only [linearOutcome, linearOutcomeW, treatedShare_eq_expoShare]

/-- [The graph's weights have absolute row sums at most one](goal). -/
lemma sum_abs_shareW_le (G : Graph U) (i : U) : ∑ j, |G.shareW i j| ≤ 1 := by
  unfold Graph.shareW
  have hd := G.degC_pos i
  simp only [apply_ite abs, abs_zero, abs_of_pos (one_div_pos.mpr hd)]
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    div_le_one hd]
  exact le_max_right _ _

variable (clus : U → C) (a : U → U → ℝ)

/-- The [same-cluster share](goal) `wᵢ = ∑_{c(j) = c(i)} a_{ij}` of [a unit](hyp:i). -/
noncomputable def sameShare (i : U) : ℝ := ∑ j, if clus j = clus i then a i j else 0

/-- The [cross-cluster share](goal) `xᵢ = ∑_{c(j) ≠ c(i)} a_{ij}` of [a unit](hyp:i). -/
noncomputable def crossShare (i : U) : ℝ := ∑ j, if clus j = clus i then 0 else a i j

/-- The [size-weighted cross share](goal) `zᵢ = ∑_{c(j) ≠ c(i)} a_{ij} n_{c(j)}` of [a
unit](hyp:i). -/
noncomputable def crossSize (i : U) : ℝ :=
  ∑ j, if clus j = clus i then 0 else a i j * clusterSize clus (clus j)

/-- The [cross-cluster in-weight](goal) `γᵢ = ∑_{c(j) ≠ c(i)} a_{ji}` of [a unit](hyp:i): how
much other clusters' units weight it. -/
noncomputable def crossIn (i : U) : ℝ := ∑ j, if clus i = clus j then 0 else a j i

omit [DecidableEq U] [Fintype C] in
lemma sum_ite_same (i : U) (A B : ℝ) :
    ∑ j, a i j * (if clus j = clus i then A else B)
      = A * sameShare clus a i + B * crossShare clus a i := by
  unfold sameShare crossShare
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

omit [DecidableEq U] [Fintype C] in
/-- `∑ᵢ ∑ⱼ 1{c(j) ≠ c(i)} a_{ij} eⱼ = ∑ᵢ γᵢ eᵢ`. -/
lemma sum_cross_swap (e : U → ℝ) :
    ∑ i, ∑ j, (if clus j = clus i then 0 else a i j) * e j = ∑ i, crossIn clus a i * e i := by
  rw [Finset.sum_comm]
  unfold crossIn
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]

omit [DecidableEq U] [Fintype C] in
/-- `∑ᵢ n_{c(i)} γᵢ = ∑ᵢ zᵢ`. -/
lemma sum_clusterSize_mul_crossIn :
    ∑ i, (clusterSize clus (clus i) : ℝ) * crossIn clus a i = ∑ i, crossSize clus a i := by
  rw [show (∑ i, (clusterSize clus (clus i) : ℝ) * crossIn clus a i)
      = ∑ i, crossIn clus a i * (clusterSize clus (clus i) : ℝ) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, ← sum_cross_swap]
  unfold crossSize
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

variable (α τ : U → ℝ) (φ₁ φ₀ p : ℝ)

/-- `E A₁ = ∑ᵢ [p(αᵢ + τᵢ) + φ₁(p wᵢ + p² xᵢ)]` (`mu_a1` in `clustersel.hajek`). -/
noncomputable def expoMuA1 : ℝ :=
  ∑ i, (p * (α i + τ i) + φ₁ * (p * sameShare clus a i + p ^ 2 * crossShare clus a i))

/-- `E A₀ = ∑ᵢ [(1 − p)αᵢ + φ₀ p(1 − p) xᵢ]` (`mu_a0`). -/
noncomputable def expoMuA0 : ℝ :=
  ∑ i, ((1 - p) * α i + φ₀ * (p * (1 - p)) * crossShare clus a i)

/-- `Cov(A₁, B₁) = p(1 − p) ∑ᵢ [n_{c(i)}(αᵢ + τᵢ) + φ₁(n_{c(i)} wᵢ + p(n_{c(i)} xᵢ + zᵢ))]`
(`c1`). -/
noncomputable def expoC1 : ℝ :=
  p * (1 - p) * ∑ i, ((clusterSize clus (clus i) : ℝ) * (α i + τ i)
    + φ₁ * ((clusterSize clus (clus i) : ℝ) * sameShare clus a i
      + p * ((clusterSize clus (clus i) : ℝ) * crossShare clus a i + crossSize clus a i)))

/-- `Cov(A₀, B₁) = p(1 − p) ∑ᵢ [−n_{c(i)} αᵢ + φ₀((1 − p) zᵢ − p n_{c(i)} xᵢ)]` (`c0`). -/
noncomputable def expoC0 : ℝ :=
  p * (1 - p) * ∑ i, (-((clusterSize clus (clus i) : ℝ) * α i)
    + φ₀ * ((1 - p) * crossSize clus a i - p
    * ((clusterSize clus (clus i) : ℝ) * crossShare clus a i)))

/-- `_ratio_terms` of `clustersel.hajek`: the [leading term](goal)
`(μ_{A₁} V/μ₁ − C₁)/μ₁² − (μ_{A₀} V/μ₀ + C₀)/μ₀²` with `V = p(1 − p) S₂`, `μ₁ = pn`,
`μ₀ = (1 − p)n`, from [the arm moments](hyp:μA1,μA0,C1,C0), [`S₂ = ∑ₖ nₖ²`](hyp:S2), [the
population size](hyp:n) and [the treatment probability](hyp:p). -/
noncomputable def ratioTerms (μA1 μA0 C1 C0 S2 n p : ℝ) : ℝ :=
  (μA1 * (p * (1 - p) * S2) / (p * n) - C1) / (p * n) ^ 2
    - (μA0 * (p * (1 - p) * S2) / ((1 - p) * n) + C0) / ((1 - p) * n) ^ 2

/-- The [closed-form leading term of the Hájek bias under linear exposure](goal),
`clustersel.hajek.hajek_bias_leading_term_linear_exposure`, for [a clustering](hyp:clus),
[weights](hyp:a), [baselines](hyp:α), [direct effects](hyp:τ), [spillover
coefficients](hyp:φ₁,φ₀) and [a treatment probability](hyp:p). -/
noncomputable def hajekLeadExpo : ℝ :=
  ratioTerms (expoMuA1 clus a α τ φ₁ p) (expoMuA0 clus a α φ₀ p) (expoC1 clus a α τ φ₁ p)
    (expoC0 clus a α φ₀ p) (∑ c, (clusterSize clus c : ℝ) ^ 2) (Fintype.card U) p

/-- The [linear coefficient of the treated total](goal) `αᵢ + τᵢ + φ₁(wᵢ + p xᵢ) + φ₁ p γᵢ` of
[a unit](hyp:i). -/
noncomputable def lin1 (i : U) : ℝ :=
  α i + τ i + φ₁ * (sameShare clus a i + p * crossShare clus a i) + φ₁ * p * crossIn clus a i

/-- The [linear coefficient of the control total](goal) `−αᵢ − φ₀ p xᵢ + φ₀(1 − p) γᵢ` of [a
unit](hyp:i). -/
noncomputable def lin0 (i : U) : ℝ :=
  -α i - φ₀ * p * crossShare clus a i + φ₀ * (1 - p) * crossIn clus a i

/-- The [unit-level linear form](goal) `∑ᵢ bᵢ (Dᵢ − p)` of [weights `b`](hyp:b). -/
noncomputable def linU (b : U → ℝ) (z : C → Bool) : ℝ := ∑ i, b i * (unitTreatInd clus i z - p)

omit [DecidableEq U] in
lemma linU_eq (b : U → ℝ) (z : C → Bool) :
    linU clus p b z = coinSum p (clusterTotal clus b) univ z := by
  rw [← sum_mul_unitTreatInd_sub]
  unfold linU
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq U] [Fintype C] in
/-- Per unit, `Dᵢ Yᵢ` splits into a constant, a linear and a quadratic part in the `eⱼ = Dⱼ − p`. -/
lemma unit_treated (i : U) (z : C → Bool) :
    unitTreatInd clus i z * linearOutcomeW a α τ φ₁ φ₀ i (lift clus z)
      = (p * (α i + τ i) + φ₁ * (p * sameShare clus a i + p ^ 2 * crossShare clus a i))
        + (α i + τ i + φ₁ * (sameShare clus a i + p * crossShare clus a i))
          * (unitTreatInd clus i z - p)
        + φ₁ * p * ∑ j, (if clus j = clus i then 0 else a i j) * (unitTreatInd clus j z - p)
        + ∑ j, φ₁ * a i j * (if clus i = clus j then 0
            else cen p (clus i) z * cen p (clus j) z) := by
  set D := fun k => unitTreatInd clus k z
  have hlift : ∀ k, (if lift clus z k then (1 : ℝ) else 0) = D k := fun _ => rfl
  have h1 : D i * linearOutcomeW a α τ φ₁ φ₀ i (lift clus z)
      = D i * (α i + τ i) + φ₁ * ∑ j, a i j * (D i * D j) := by
    simp only [linearOutcomeW, expoShare, hlift]
    rcases unitTreatInd_cases clus i z with h | h <;> simp only [D, h] <;> simp
  have hpair : ∀ j, a i j * (D i * D j)
      = a i j * (if clus j = clus i then p else p ^ 2)
        + (D i - p) * (a i j * (if clus j = clus i then 1 else p))
        + p * ((if clus j = clus i then 0 else a i j) * (D j - p))
        + a i j * (if clus i = clus j then 0 else cen p (clus i) z * cen p (clus j) z) := by
    intro j
    have hc : ∀ k, cen p (clus k) z = D k - p := fun _ => rfl
    by_cases hj : clus j = clus i
    · have hD : D j = D i := by simp only [D, unitTreatInd, hj]
      rw [if_pos hj, if_pos hj, if_pos hj, if_pos hj.symm, hD, unitTreatInd_mul_self]
      ring
    · rw [if_neg hj, if_neg hj, if_neg hj, if_neg (Ne.symm hj), hc, hc]
      ring
  have hq : ∑ j, φ₁ * a i j * (if clus i = clus j then 0
        else cen p (clus i) z * cen p (clus j) z)
      = φ₁ * ∑ j, a i j * (if clus i = clus j then 0
        else cen p (clus i) z * cen p (clus j) z) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.sum_congr rfl fun j _ => hpair j, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_same, ← Finset.mul_sum,
    sum_ite_same, ← Finset.mul_sum, hq]
  simp only [D]
  ring

omit [DecidableEq U] [Fintype C] in
/-- Per unit, `(1 − Dᵢ) Yᵢ` splits into a constant, a linear and a quadratic part. -/
lemma unit_control (i : U) (z : C → Bool) :
    (1 - unitTreatInd clus i z) * linearOutcomeW a α τ φ₁ φ₀ i (lift clus z)
      = ((1 - p) * α i + φ₀ * (p * (1 - p)) * crossShare clus a i)
        + (-α i - φ₀ * p * crossShare clus a i) * (unitTreatInd clus i z - p)
        + φ₀ * (1 - p) * ∑ j, (if clus j = clus i then 0 else a i j) * (unitTreatInd clus j z - p)
        + ∑ j, -(φ₀ * a i j) * (if clus i = clus j then 0
            else cen p (clus i) z * cen p (clus j) z) := by
  set D := fun k => unitTreatInd clus k z
  have hlift : ∀ k, (if lift clus z k then (1 : ℝ) else 0) = D k := fun _ => rfl
  have h1 : (1 - D i) * linearOutcomeW a α τ φ₁ φ₀ i (lift clus z)
      = (1 - D i) * α i + φ₀ * ∑ j, a i j * ((1 - D i) * D j) := by
    simp only [linearOutcomeW, expoShare, hlift]
    rcases unitTreatInd_cases clus i z with h | h <;> simp only [D, h] <;> simp
  have hpair : ∀ j, a i j * ((1 - D i) * D j)
      = a i j * (if clus j = clus i then 0 else p * (1 - p))
        + (D i - p) * (a i j * (if clus j = clus i then 0 else -p))
        + (1 - p) * ((if clus j = clus i then 0 else a i j) * (D j - p))
        + -1 * (a i j * (if clus i = clus j then 0
          else cen p (clus i) z * cen p (clus j) z)) := by
    intro j
    have hc : ∀ k, cen p (clus k) z = D k - p := fun _ => rfl
    by_cases hj : clus j = clus i
    · have hD : D j = D i := by simp only [D, unitTreatInd, hj]
      rw [if_pos hj, if_pos hj, if_pos hj, if_pos hj.symm, hD,
        show (1 - D i) * D i = D i - D i * D i by ring, unitTreatInd_mul_self]
      ring
    · rw [if_neg hj, if_neg hj, if_neg hj, if_neg (Ne.symm hj), hc, hc]
      ring
  have hq : ∑ j, -(φ₀ * a i j) * (if clus i = clus j then 0
        else cen p (clus i) z * cen p (clus j) z)
      = φ₀ * (-1 * ∑ j, a i j * (if clus i = clus j then 0
        else cen p (clus i) z * cen p (clus j) z)) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.sum_congr rfl fun j _ => hpair j, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_same, ← Finset.mul_sum,
    sum_ite_same, ← Finset.mul_sum, ← Finset.mul_sum, hq]
  simp only [D]
  ring

omit [DecidableEq U] [Fintype C] in
/-- **The treated total, decomposed.** `A₁ = E A₁ + ∑ᵢ lin1ᵢ eᵢ + ∑_{c(i) ≠ c(j)} φ₁ a_{ij} eᵢ eⱼ`
with `eᵢ = Dᵢ − p`. -/
theorem armTot1_expo (z : C → Bool) :
    armTot1 clus (linearOutcomeW a α τ φ₁ φ₀) z
      = expoMuA1 clus a α τ φ₁ p + linU clus p (lin1 clus a α τ φ₁ p) z
        + quadU clus p (fun i j => φ₁ * a i j) z := by
  unfold armTot1
  simp only [unit_treated clus a α τ φ₁ φ₀ p]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cross_swap]
  have hlin : linU clus p (lin1 clus a α τ φ₁ p) z
      = ∑ i, (α i + τ i + φ₁ * (sameShare clus a i + p * crossShare clus a i))
          * (unitTreatInd clus i z - p)
        + φ₁ * p * ∑ i, crossIn clus a i * (unitTreatInd clus i z - p) := by
    unfold linU lin1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]
  unfold expoMuA1 quadU
  ring

omit [DecidableEq U] [Fintype C] in
/-- **The control total, decomposed.** `A₀ = E A₀ + ∑ᵢ lin0ᵢ eᵢ − ∑_{c(i) ≠ c(j)} φ₀ a_{ij} eᵢ eⱼ`.
-/ theorem armTot0_expo (z : C → Bool) :
    armTot0 clus (linearOutcomeW a α τ φ₁ φ₀) z
      = expoMuA0 clus a α φ₀ p + linU clus p (lin0 clus a α φ₀ p) z
        + quadU clus p (fun i j => -(φ₀ * a i j)) z := by
  unfold armTot0
  simp only [unit_control clus a α τ φ₁ φ₀ p]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cross_swap]
  have hlin : linU clus p (lin0 clus a α φ₀ p) z
      = ∑ i, (-α i - φ₀ * p * crossShare clus a i) * (unitTreatInd clus i z - p)
        + φ₀ * (1 - p) * ∑ i, crossIn clus a i * (unitTreatInd clus i z - p) := by
    unfold linU lin0
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]
  unfold expoMuA0 quadU
  ring

omit [DecidableEq U] [Fintype C] in
/-- `∑ᵢ lin1ᵢ n_{c(i)}` is the sum in `expoC1`. -/
lemma sum_lin1_mul :
    ∑ i, lin1 clus a α τ φ₁ p i * (clusterSize clus (clus i) : ℝ)
      = ∑ i, ((clusterSize clus (clus i) : ℝ) * (α i + τ i)
        + φ₁ * ((clusterSize clus (clus i) : ℝ) * sameShare clus a i
          + p * ((clusterSize clus (clus i) : ℝ) * crossShare clus a i + crossSize clus a i))) := by
  have h := sum_clusterSize_mul_crossIn clus a
  calc _ = ∑ i, ((clusterSize clus (clus i) : ℝ) * (α i + τ i)
          + φ₁ * ((clusterSize clus (clus i) : ℝ) * sameShare clus a i
            + p * ((clusterSize clus (clus i) : ℝ) * crossShare clus a i)))
        + φ₁ * p * ∑ i, (clusterSize clus (clus i) : ℝ) * crossIn clus a i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold lin1; ring
    _ = _ := by
        rw [h, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq U] [Fintype C] in
/-- `∑ᵢ lin0ᵢ n_{c(i)}` is the sum in `expoC0`. -/
lemma sum_lin0_mul :
    ∑ i, lin0 clus a α φ₀ p i * (clusterSize clus (clus i) : ℝ)
      = ∑ i, (-((clusterSize clus (clus i) : ℝ) * α i)
        + φ₀ * ((1 - p) * crossSize clus a i
          - p * ((clusterSize clus (clus i) : ℝ) * crossShare clus a i))) := by
  have h := sum_clusterSize_mul_crossIn clus a
  calc _ = ∑ i, (-((clusterSize clus (clus i) : ℝ) * α i)
          - φ₀ * (p * ((clusterSize clus (clus i) : ℝ) * crossShare clus a i)))
        + φ₀ * (1 - p) * ∑ i, (clusterSize clus (clus i) : ℝ) * crossIn clus a i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold lin0; ring
    _ = _ := by
        rw [h, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

end Model

/-! ### The closed form of the leading term -/

section Closed

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (a : U → U → ℝ) (α τ : U → ℝ) (φ₁ φ₀ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] in
lemma E_linU (b : U → ℝ) : (design (C := C) p hp0.le hp1.le).E (linU clus p b) = 0 := by
  rw [show linU clus p b = coinSum p (clusterTotal clus b) univ from funext (linU_eq clus p b)]
  exact E_coinSum p hp0 hp1 _ _

omit [DecidableEq U] in
/-- [`E A₁ = μ_{A₁}`](goal) under linear exposure. -/
theorem E_armTot1_expo :
    (design (C := C) p hp0.le hp1.le).E (armTot1 clus (linearOutcomeW a α τ φ₁ φ₀))
      = expoMuA1 clus a α τ φ₁ p := by
  rw [(design (C := C) p hp0.le hp1.le).E_congr (armTot1_expo clus a α τ φ₁ φ₀ p),
    FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const, E_linU clus p hp0 hp1,
    E_quadU clus p hp0 hp1]
  ring

omit [DecidableEq U] in
/-- [`E A₀ = μ_{A₀}`](goal) under linear exposure. -/
theorem E_armTot0_expo :
    (design (C := C) p hp0.le hp1.le).E (armTot0 clus (linearOutcomeW a α τ φ₁ φ₀))
      = expoMuA0 clus a α φ₀ p := by
  rw [(design (C := C) p hp0.le hp1.le).E_congr (armTot0_expo clus a α τ φ₁ φ₀ p),
    FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const, E_linU clus p hp0 hp1,
    E_quadU clus p hp0 hp1]
  ring

omit [DecidableEq U] in
/-- `Cov(A₁, B₁) = p(1 − p) ∑ᵢ lin1ᵢ n_{c(i)}` under linear exposure. -/
lemma cov_armTot1_expo_lin :
    (design (C := C) p hp0.le hp1.le).Cov (armTot1 clus (linearOutcomeW a α τ φ₁ φ₀))
        (armCnt1 clus)
      = p * (1 - p) * ∑ i, lin1 clus a α τ φ₁ p i * (clusterSize clus (clus i) : ℝ) := by
  unfold FiniteDesign.Cov
  rw [E_armTot1_expo clus a α τ φ₁ φ₀ p hp0 hp1, E_armCnt1 clus p hp0 hp1]
  have h : ∀ z, (armTot1 clus (linearOutcomeW a α τ φ₁ φ₀) z - expoMuA1 clus a α τ φ₁ p)
      * (armCnt1 clus z - p * Fintype.card U)
      = coinSum p (clusterTotal clus (lin1 clus a α τ φ₁ p)) univ z
          * coinSum p (fun c => (clusterSize clus c : ℝ)) univ z
        + quadU clus p (fun i j => φ₁ * a i j) z
          * coinSum p (fun c => (clusterSize clus c : ℝ)) univ z := fun z => by
    rw [armTot1_expo clus a α τ φ₁ φ₀ p, armCnt1_sub clus p z, linU_eq]
    ring
  rw [(design (C := C) p hp0.le hp1.le).E_congr h, FiniteDesign.E_add,
    E_coinSum_mul p hp0 hp1, E_quadU_mul clus p hp0 hp1, sum_clusterTotal_mul]
  ring

omit [DecidableEq U] in
/-- [`Cov(A₁, B₁) = C₁`](goal) under linear exposure. -/
theorem cov_armTot1_expo :
    (design (C := C) p hp0.le hp1.le).Cov (armTot1 clus (linearOutcomeW a α τ φ₁ φ₀))
        (armCnt1 clus) = expoC1 clus a α τ φ₁ p := by
  rw [cov_armTot1_expo_lin clus a α τ φ₁ φ₀ p hp0 hp1, sum_lin1_mul]
  rfl

omit [DecidableEq U] in
/-- `Cov(A₀, B₀) = −p(1 − p) ∑ᵢ lin0ᵢ n_{c(i)}` under linear exposure. -/
lemma cov_armTot0_expo_lin :
    (design (C := C) p hp0.le hp1.le).Cov (armTot0 clus (linearOutcomeW a α τ φ₁ φ₀))
        (armCnt0 clus)
      = -(p * (1 - p) * ∑ i, lin0 clus a α φ₀ p i * (clusterSize clus (clus i) : ℝ)) := by
  unfold FiniteDesign.Cov
  rw [E_armTot0_expo clus a α τ φ₁ φ₀ p hp0 hp1, E_armCnt0 clus p hp0 hp1]
  have h : ∀ z, (armTot0 clus (linearOutcomeW a α τ φ₁ φ₀) z - expoMuA0 clus a α φ₀ p)
      * (armCnt0 clus z - (1 - p) * Fintype.card U)
      = -(coinSum p (clusterTotal clus (lin0 clus a α φ₀ p)) univ z
          * coinSum p (fun c => (clusterSize clus c : ℝ)) univ z
        + quadU clus p (fun i j => -(φ₀ * a i j)) z
          * coinSum p (fun c => (clusterSize clus c : ℝ)) univ z) := fun z => by
    rw [armTot0_expo clus a α τ φ₁ φ₀ p, armCnt0_sub clus p z, linU_eq]
    ring
  rw [(design (C := C) p hp0.le hp1.le).E_congr h, FiniteDesign.E_neg, FiniteDesign.E_add,
    E_coinSum_mul p hp0 hp1, E_quadU_mul clus p hp0 hp1, sum_clusterTotal_mul]
  ring

omit [DecidableEq U] in
/-- [`Cov(A₀, B₀) = −C₀`](goal) under linear exposure (`C₀ = Cov(A₀, B₁)`). -/
theorem cov_armTot0_expo :
    (design (C := C) p hp0.le hp1.le).Cov (armTot0 clus (linearOutcomeW a α τ φ₁ φ₀))
        (armCnt0 clus) = -expoC0 clus a α φ₀ p := by
  rw [cov_armTot0_expo_lin clus a α τ φ₁ φ₀ p hp0 hp1, sum_lin0_mul]
  rfl

omit [DecidableEq U] in
/-- **The closed form of the leading term under linear exposure.** For [a nonempty
population](hyp:hU) under Bernoulli(`p`) cluster randomization and the weighted linear exposure
model (any weights: directed, weighted, self-loops, isolated units), [`L₁ − L₀` is
`hajek_bias_leading_term_linear_exposure`](goal) (`hajekLeadExpo`). -/
theorem lead_linearOutcomeW (hU : 0 < Fintype.card U) :
    hajekLeadGen clus (linearOutcomeW a α τ φ₁ φ₀) p hp0 hp1
      = hajekLeadExpo clus a α τ φ₁ φ₀ p := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  unfold hajekLeadGen ratioLead hajekLeadExpo ratioTerms
  rw [E_armTot1_expo clus a α τ φ₁ φ₀ p hp0 hp1, E_armCnt1 clus p hp0 hp1,
    var_armCnt1 clus p hp0 hp1, cov_armTot1_expo clus a α τ φ₁ φ₀ p hp0 hp1,
    E_armTot0_expo clus a α τ φ₁ φ₀ p hp0 hp1, E_armCnt0 clus p hp0 hp1,
    var_armCnt0 clus p hp0 hp1, cov_armTot0_expo clus a α τ φ₁ φ₀ p hp0 hp1]
  ring

/-- **The library's model.** For `linearOutcome` on [a graph](hyp:G), [`L₁ − L₀` is the closed
form with the graph's row-normalized weights](goal) (with [a nonempty population](hyp:hU)). -/
theorem lead_linearOutcome (G : Graph U) (τd : ℝ) (hU : 0 < Fintype.card U) :
    hajekLeadGen clus (linearOutcome G α τd φ₁ φ₀) p hp0 hp1
      = hajekLeadExpo clus G.shareW α (fun _ => τd) φ₁ φ₀ p := by
  rw [linearOutcome_eq_linearOutcomeW]
  exact lead_linearOutcomeW clus _ α _ φ₁ φ₀ p hp0 hp1 hU

end Closed

/-! ### The remainder after the leading term under linear exposure -/

section Remainder

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (a : U → U → ℝ) (α τ : U → ℝ) (φ₁ φ₀ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] in
lemma abs_expoShare_le (ha : ∀ i, ∑ j, |a i j| ≤ 1) (i : U) (d : U → Bool) :
    |expoShare a i d| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (ha i))
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  split_ifs <;> norm_num

omit [DecidableEq U] in
/-- [Outcomes are bounded by `3M`](goal) when [baselines, direct effects and spillover
coefficients are bounded by `M`](hyp:hα,hτ,hφ₁,hφ₀) and [weights have absolute row sums at most
one](hyp:ha). -/
lemma abs_linearOutcomeW_le (M : ℝ) (hα : ∀ i, |α i| ≤ M) (hτ : ∀ i, |τ i| ≤ M) (hφ₁ : |φ₁| ≤ M)
    (hφ₀ : |φ₀| ≤ M) (ha : ∀ i, ∑ j, |a i j| ≤ 1) (i : U) (d : U → Bool) :
    |linearOutcomeW a α τ φ₁ φ₀ i d| ≤ 3 * M := by
  have hs := abs_expoShare_le a ha i d
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ₁
  have h1 : |φ₁ * expoShare a i d| ≤ M := by
    rw [abs_mul]; exact (mul_le_mul hφ₁ hs (abs_nonneg _) hM).trans (le_of_eq (mul_one M))
  have h0 : |φ₀ * expoShare a i d| ≤ M := by
    rw [abs_mul]; exact (mul_le_mul hφ₀ hs (abs_nonneg _) hM).trans (le_of_eq (mul_one M))
  unfold linearOutcomeW
  cases d i
  · simp only [Bool.false_eq_true, if_false, mul_zero, add_zero, zero_mul, sub_zero, mul_one]
    exact (abs_add_le _ _).trans (by linarith [hα i])
  · simp only [if_true, mul_one, sub_self, mul_zero, zero_mul, add_zero]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (α i) (τ i)
    linarith [hα i, hτ i]

omit [DecidableEq U] [Fintype C] in
lemma abs_sameShare_add_abs_crossShare_le (i : U) :
    |sameShare clus a i| + |crossShare clus a i| ≤ ∑ j, |a i j| := by
  unfold sameShare crossShare
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans
    (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

omit [DecidableEq U] [Fintype C] in
lemma sum_abs_crossIn_le (ha : ∀ i, ∑ j, |a i j| ≤ 1) :
    ∑ i, |crossIn clus a i| ≤ Fintype.card U := by
  calc ∑ i, |crossIn clus a i| ≤ ∑ i, ∑ j, |a j i| := Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          split_ifs <;> simp)
    _ = ∑ j, ∑ i, |a j i| := Finset.sum_comm
    _ ≤ ∑ _j : U, (1 : ℝ) := Finset.sum_le_sum fun j _ => ha j
    _ = Fintype.card U := by simp

omit [DecidableEq U] [Fintype C] in
include hp0 hp1 in
/-- The [treated residual's linear weights have ℓ¹ norm at most `7Mn`](goal). -/
lemma sum_abs_lin1_sub_le (M R : ℝ) (hα : ∀ i, |α i| ≤ M) (hτ : ∀ i, |τ i| ≤ M)
    (hφ₁ : |φ₁| ≤ M) (ha : ∀ i, ∑ j, |a i j| ≤ 1) (hR : |R| ≤ 3 * M) :
    ∑ i, |lin1 clus a α τ φ₁ p i - R| ≤ 7 * M * Fintype.card U := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ₁
  have hpt : ∀ i, |lin1 clus a α τ φ₁ p i - R|
      ≤ 5 * M + M * ∑ j, |a i j| + M * |crossIn clus a i| := fun i => by
    have hw := abs_sameShare_add_abs_crossShare_le clus a i
    have e1 : |φ₁ * (sameShare clus a i + p * crossShare clus a i)| ≤ M * ∑ j, |a i j| := by
      rw [abs_mul]
      refine mul_le_mul hφ₁ ?_ (abs_nonneg _) hM
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hp0]
      nlinarith [abs_nonneg (crossShare clus a i)]
    have e2 : |φ₁ * p * crossIn clus a i| ≤ M * |crossIn clus a i| := by
      rw [abs_mul, abs_mul, abs_of_pos hp0]
      have := mul_le_mul hφ₁ (le_of_lt hp1) (le_of_lt hp0) hM
      exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans
        (by nlinarith [abs_nonneg (crossIn clus a i)])
    unfold lin1
    have t1 := abs_sub (α i + τ i + φ₁ * (sameShare clus a i + p * crossShare clus a i)
      + φ₁ * p * crossIn clus a i) R
    have t2 := abs_add_le (α i + τ i + φ₁ * (sameShare clus a i + p * crossShare clus a i))
      (φ₁ * p * crossIn clus a i)
    have t3 := abs_add_le (α i + τ i) (φ₁ * (sameShare clus a i + p * crossShare clus a i))
    have t4 := abs_add_le (α i) (τ i)
    linarith [hα i, hτ i]
  have hrow : ∑ i, ∑ j, |a i j| ≤ Fintype.card U :=
    (Finset.sum_le_sum fun i _ => ha i).trans (by simp)
  have hin := sum_abs_crossIn_le clus a ha
  calc _ ≤ ∑ i, (5 * M + M * ∑ j, |a i j| + M * |crossIn clus a i|) := Finset.sum_le_sum fun i _ =>
         hpt i
    _ = 5 * M * Fintype.card U + M * ∑ i, ∑ j, |a i j| + M * ∑ i, |crossIn clus a i| := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ _ := by nlinarith

omit [DecidableEq U] [Fintype C] in
include hp0 hp1 in
/-- The [control residual's linear weights have ℓ¹ norm at most `7Mn`](goal). -/
lemma sum_abs_lin0_add_le (M R : ℝ) (hα : ∀ i, |α i| ≤ M) (hφ₀ : |φ₀| ≤ M)
    (ha : ∀ i, ∑ j, |a i j| ≤ 1) (hR : |R| ≤ 3 * M) :
    ∑ i, |lin0 clus a α φ₀ p i + R| ≤ 7 * M * Fintype.card U := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ₀
  have hpt : ∀ i, |lin0 clus a α φ₀ p i + R|
      ≤ 4 * M + M * ∑ j, |a i j| + M * |crossIn clus a i| := fun i => by
    have hw := abs_sameShare_add_abs_crossShare_le clus a i
    have e1 : |φ₀ * p * crossShare clus a i| ≤ M * ∑ j, |a i j| := by
      rw [abs_mul, abs_mul, abs_of_pos hp0]
      have := mul_le_mul hφ₀ (le_of_lt hp1) (le_of_lt hp0) hM
      exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans
        (by nlinarith [abs_nonneg (crossShare clus a i), abs_nonneg (sameShare clus a i)])
    have e2 : |φ₀ * (1 - p) * crossIn clus a i| ≤ M * |crossIn clus a i| := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - p)]
      have := mul_le_mul hφ₀ (by linarith : 1 - p ≤ 1) (by linarith : (0 : ℝ) ≤ 1 - p) hM
      exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans
        (by nlinarith [abs_nonneg (crossIn clus a i)])
    unfold lin0
    have t1 := abs_add_le (-α i - φ₀ * p * crossShare clus a i + φ₀ * (1 - p) * crossIn clus a i) R
    have t2 := abs_add_le (-α i - φ₀ * p * crossShare clus a i) (φ₀ * (1 - p) * crossIn clus a i)
    have t3 := abs_sub (-α i) (φ₀ * p * crossShare clus a i)
    rw [abs_neg] at t3
    linarith [hα i]
  have hrow : ∑ i, ∑ j, |a i j| ≤ Fintype.card U :=
    (Finset.sum_le_sum fun i _ => ha i).trans (by simp)
  have hin := sum_abs_crossIn_le clus a ha
  have hn : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
  calc _ ≤ ∑ i, (4 * M + M * ∑ j, |a i j| + M * |crossIn clus a i|) := Finset.sum_le_sum fun i _ =>
         hpt i
    _ = 4 * M * Fintype.card U + M * ∑ i, ∑ j, |a i j| + M * ∑ i, |crossIn clus a i| := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ _ := by nlinarith

omit [DecidableEq U] [Fintype C] in
lemma sum_abs_mul_weights_le (φ M : ℝ) (hφ : |φ| ≤ M) (ha : ∀ i, ∑ j, |a i j| ≤ 1) :
    ∑ i, ∑ j, |φ * a i j| ≤ M * Fintype.card U := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ
  have hrow : ∑ i, ∑ j, |a i j| ≤ Fintype.card U :=
    (Finset.sum_le_sum fun i _ => ha i).trans (by simp)
  simp only [abs_mul, ← Finset.mul_sum]
  exact mul_le_mul hφ hrow (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    abs_nonneg _) hM

lemma quadArmRem_mono (σ2 Ev s Bn Qn c S2 S4 Bn' Qn' c' : ℝ) (hσ : 0 ≤ σ2) (hEv : 0 < Ev)
    (hs : 0 ≤ s) (hS2 : 0 ≤ S2) (hS4 : 0 ≤ S4) (hB : Bn ≤ Bn') (hQ : Qn ≤ Qn') (hc : c ≤ c') :
    quadArmRem σ2 Ev s Bn Qn c S2 S4 ≤ quadArmRem σ2 Ev s Bn' Qn' c' S2 S4 := by
  unfold quadArmRem
  have h3 : 0 < Ev ^ 3 := by positivity
  have h4 : 0 < Ev ^ 4 := by positivity
  gcongr

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma linU_add_const (b : U → ℝ) (t : ℝ) (z : C → Bool) :
    linU clus p (fun i => b i + t) z
      = linU clus p b z + t * (armCnt1 clus z - p * Fintype.card U) := by
  unfold linU armCnt1
  simp only [add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq U] in
/-- **Treated arm under linear exposure, third order.** With [baselines, direct effects and
spillovers bounded by `M`](hyp:hα,hτ,hφ₁,hφ₀), [weights of absolute row sums at most
one](hyp:ha) and [clusters of at most `s` units](hyp:hs0,hs), [the treated mean's ratio bias is
its leading term up to `quadArmRem` with `Bn = 7Mn`, `Qn = Mn`, `c = 6M`](goal). -/
theorem hajek_treated_lead_le_expo (M : ℝ) (hα : ∀ i, |α i| ≤ M) (hτ : ∀ i, |τ i| ≤ M)
    (hφ₁ : |φ₁| ≤ M) (hφ₀ : |φ₀| ≤ M) (ha : ∀ i, ∑ j, |a i j| ≤ 1)
    (hU : 0 < Fintype.card U) (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ k, (clusterSize clus k : ℝ) ≤ s) :
    |(design (C := C) p hp0.le hp1.le).E (treatedMean clus (linearOutcomeW a α τ φ₁ φ₀))
        - (design (C := C) p hp0.le hp1.le).E (armTot1 clus (linearOutcomeW a α τ φ₁ φ₀))
          / (design (C := C) p hp0.le hp1.le).E (armCnt1 clus)
        - ratioLead (design (C := C) p hp0.le hp1.le) (armTot1 clus (linearOutcomeW a α τ φ₁ φ₀))
            (armCnt1 clus)|
      ≤ quadArmRem (p * (1 - p)) (p * Fintype.card U) s (7 * M * Fintype.card U)
          (M * Fintype.card U) (6 * M) (∑ k, (clusterSize clus k : ℝ) ^ 2)
          (∑ k, (clusterSize clus k : ℝ) ^ 4) := by
  set D := design (C := C) p hp0.le hp1.le
  set μ := linearOutcomeW a α τ φ₁ φ₀
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ₁
  have hY : ∀ i d, |μ i d| ≤ 3 * M := abs_linearOutcomeW_le a α τ φ₁ φ₀ M hα hτ hφ₁ hφ₀ ha
  have hE : D.E (armCnt1 clus) = p * Fintype.card U := E_armCnt1 clus p hp0 hp1
  have hEpos : 0 < D.E (armCnt1 clus) := by rw [hE]; positivity
  have hR : |D.E (armTot1 clus μ) / D.E (armCnt1 clus)| ≤ 3 * M :=
    abs_div_le_of_abs_le_mul (by linarith) hEpos.le
      ((abs_E_le_E D (abs_armTot1_le clus μ (3 * M) hY)).trans
        (le_of_eq (FiniteDesign.E_const_mul ..)))
  set R := D.E (armTot1 clus μ) / D.E (armCnt1 clus) with hRdef
  have hc : ∀ z, |treatedMean clus μ z - R| ≤ 6 * M := fun z =>
    (abs_sub _ _).trans (by linarith [abs_treatedMean_le clus μ (3 * M) (by linarith) hY z])
  have hvY : ∀ z, armCnt1 clus z - D.E (armCnt1 clus)
      = 1 * coinSum p (fun k => (clusterSize clus k : ℝ)) univ z := fun z => by
    rw [hE, armCnt1_sub clus p z, one_mul]
  have hEA : D.E (armTot1 clus μ) = R * (p * Fintype.card U) := by
    rw [hRdef, hE, div_mul_cancel₀ _ (by positivity)]
  have hu : ∀ z, armTot1 clus μ z - R * armCnt1 clus z
      = coinSum p (clusterTotal clus fun i => lin1 clus a α τ φ₁ p i + -R) univ z
        + quadU clus p (fun i j => φ₁ * a i j) z := fun z => by
    rw [← linU_eq, linU_add_const, armTot1_expo clus a α τ φ₁ φ₀ p z,
      ← E_armTot1_expo clus a α τ φ₁ φ₀ p hp0 hp1, hEA]
    ring
  have key := abs_E_ratio_sub_lead_le_quad clus p hp0 hp1 _ _ _
    (treatedMean_mul_armCnt1 clus μ) hEpos 1 (by norm_num) hvY _ _ hu (6 * M) hc s hs0 hs
  rw [← hE]
  refine key.trans (quadArmRem_mono _ _ _ _ _ _ _ _ _ _ _ (sigma2_pos p hp0 hp1).le
    (by positivity) hs0 (Finset.sum_nonneg fun k _ => sq_nonneg _)
    (Finset.sum_nonneg fun k _ => by positivity) ?_
    (sum_abs_mul_weights_le a φ₁ M hφ₁ ha) le_rfl)
  simp only [← sub_eq_add_neg]
  exact sum_abs_lin1_sub_le clus a α τ φ₁ p hp0 hp1 M R hα hτ hφ₁ ha hR

omit [DecidableEq U] in
/-- **Control arm under linear exposure, third order.** As `hajek_treated_lead_le_expo`, with
`E B₀ = (1 − p)n`. -/
theorem hajek_control_lead_le_expo (M : ℝ) (hα : ∀ i, |α i| ≤ M) (hτ : ∀ i, |τ i| ≤ M)
    (hφ₁ : |φ₁| ≤ M) (hφ₀ : |φ₀| ≤ M) (ha : ∀ i, ∑ j, |a i j| ≤ 1)
    (hU : 0 < Fintype.card U) (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ k, (clusterSize clus k : ℝ) ≤ s) :
    |(design (C := C) p hp0.le hp1.le).E (controlMean clus (linearOutcomeW a α τ φ₁ φ₀))
        - (design (C := C) p hp0.le hp1.le).E (armTot0 clus (linearOutcomeW a α τ φ₁ φ₀))
          / (design (C := C) p hp0.le hp1.le).E (armCnt0 clus)
        - ratioLead (design (C := C) p hp0.le hp1.le) (armTot0 clus (linearOutcomeW a α τ φ₁ φ₀))
            (armCnt0 clus)|
      ≤ quadArmRem (p * (1 - p)) ((1 - p) * Fintype.card U) s (7 * M * Fintype.card U)
          (M * Fintype.card U) (6 * M) (∑ k, (clusterSize clus k : ℝ) ^ 2)
          (∑ k, (clusterSize clus k : ℝ) ^ 4) := by
  set D := design (C := C) p hp0.le hp1.le
  set μ := linearOutcomeW a α τ φ₁ φ₀
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have h1p : 0 < 1 - p := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ₁
  have hY : ∀ i d, |μ i d| ≤ 3 * M := abs_linearOutcomeW_le a α τ φ₁ φ₀ M hα hτ hφ₁ hφ₀ ha
  have hE : D.E (armCnt0 clus) = (1 - p) * Fintype.card U := E_armCnt0 clus p hp0 hp1
  have hEpos : 0 < D.E (armCnt0 clus) := by rw [hE]; positivity
  have hR : |D.E (armTot0 clus μ) / D.E (armCnt0 clus)| ≤ 3 * M :=
    abs_div_le_of_abs_le_mul (by linarith) hEpos.le
      ((abs_E_le_E D (abs_armTot0_le clus μ (3 * M) hY)).trans
        (le_of_eq (FiniteDesign.E_const_mul ..)))
  set R := D.E (armTot0 clus μ) / D.E (armCnt0 clus) with hRdef
  have hc : ∀ z, |controlMean clus μ z - R| ≤ 6 * M := fun z =>
    (abs_sub _ _).trans (by linarith [abs_controlMean_le clus μ (3 * M) (by linarith) hY z])
  have hvY : ∀ z, armCnt0 clus z - D.E (armCnt0 clus)
      = -1 * coinSum p (fun k => (clusterSize clus k : ℝ)) univ z := fun z => by
    rw [hE, armCnt0_sub clus p z]; ring
  have hEA : D.E (armTot0 clus μ) = R * ((1 - p) * Fintype.card U) := by
    rw [hRdef, hE, div_mul_cancel₀ _ (by positivity)]
  have hu : ∀ z, armTot0 clus μ z - R * armCnt0 clus z
      = coinSum p (clusterTotal clus fun i => lin0 clus a α φ₀ p i + R) univ z
        + quadU clus p (fun i j => -(φ₀ * a i j)) z := fun z => by
    rw [← linU_eq, linU_add_const, armTot0_expo clus a α τ φ₁ φ₀ p z,
      ← E_armTot0_expo clus a α τ φ₁ φ₀ p hp0 hp1, hEA, armCnt0_eq]
    ring
  have key := abs_E_ratio_sub_lead_le_quad clus p hp0 hp1 _ _ _
    (controlMean_mul_armCnt0 clus μ) hEpos (-1) (by norm_num) hvY _ _ hu (6 * M) hc s hs0 hs
  rw [← hE]
  refine key.trans (quadArmRem_mono _ _ _ _ _ _ _ _ _ _ _ (sigma2_pos p hp0 hp1).le
    (by positivity) hs0 (Finset.sum_nonneg fun k _ => sq_nonneg _)
    (Finset.sum_nonneg fun k _ => by positivity)
    (sum_abs_lin0_add_le clus a α φ₀ p hp0 hp1 M R hα hφ₀ ha hR) ?_ le_rfl)
  have := sum_abs_mul_weights_le a φ₀ M hφ₀ ha
  simp only [abs_neg]
  exact this

end Remainder

/-! ### The difference in means under linear exposure -/

section MainExpo

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (a : U → U → ℝ) (α τ : U → ℝ) (φ₁ φ₀ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] in
/-- **The leading term is leading, under linear exposure.** Under Bernoulli(`p`) cluster
randomization and the weighted linear exposure model with [`|αᵢ|, |τᵢ|, |φ₁|, |φ₀| ≤
M`](hyp:hα,hτ,hφ₁,hφ₀), [weights of absolute row sums at most one](hyp:ha), [a nonempty
population](hyp:hU), [clusters of at most `s` units](hyp:hs0,hs) and [`q = (1 − p)^{K'} + p^{K'}
< 1`](hyp:hq), [`E[DIM | both arms nonempty] − E τ̂_HT − hajekLeadExpo` is at most the two arms'
third-order remainders plus `3M q + 6M q/(1 − q)`](goal). The remainders are `O(1/n²)`
(`hajek_dim_lead_le_div_K_sq_expo`). -/
theorem hajek_dim_lead_le_expo (M : ℝ) (hα : ∀ i, |α i| ≤ M) (hτ : ∀ i, |τ i| ≤ M)
    (hφ₁ : |φ₁| ≤ M) (hφ₀ : |φ₀| ≤ M) (ha : ∀ i, ∑ j, |a i j| ≤ 1)
    (hU : 0 < Fintype.card U) (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ k, (clusterSize clus k : ℝ) ≤ s)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus (linearOutcomeW a α τ φ₁ φ₀))
        - (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linearOutcomeW a α τ φ₁ φ₀))
        - hajekLeadExpo clus a α τ φ₁ φ₀ p|
      ≤ quadArmRem (p * (1 - p)) (p * Fintype.card U) s (7 * M * Fintype.card U)
          (M * Fintype.card U) (6 * M) (∑ k, (clusterSize clus k : ℝ) ^ 2)
          (∑ k, (clusterSize clus k : ℝ) ^ 4)
        + quadArmRem (p * (1 - p)) ((1 - p) * Fintype.card U) s (7 * M * Fintype.card U)
          (M * Fintype.card U) (6 * M) (∑ k, (clusterSize clus k : ℝ) ^ 2)
          (∑ k, (clusterSize clus k : ℝ) ^ 4)
        + 3 * M * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
        + 2 * (3 * M) * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
          / (1 - ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)) := by
  set D := design (C := C) p hp0.le hp1.le
  set μ := linearOutcomeW a α τ φ₁ φ₀
  set q := (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card
  set P := D.Pr (BothArms clus)
  set rem1 := quadArmRem (p * (1 - p)) (p * Fintype.card U) s (7 * M * Fintype.card U)
    (M * Fintype.card U) (6 * M) (∑ k, (clusterSize clus k : ℝ) ^ 2)
    (∑ k, (clusterSize clus k : ℝ) ^ 4)
  set rem0 := quadArmRem (p * (1 - p)) ((1 - p) * Fintype.card U) s (7 * M * Fintype.card U)
    (M * Fintype.card U) (6 * M) (∑ k, (clusterSize clus k : ℝ) ^ 2)
    (∑ k, (clusterSize clus k : ℝ) ^ 4)
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ₁
  have hY : ∀ i d, |μ i d| ≤ 3 * M := abs_linearOutcomeW_le a α τ φ₁ φ₀ M hα hτ hφ₁ hφ₀ ha
  have hqP : 1 - P ≤ q := pr_not_bothArms_le clus p hp0 hp1
  have hP : 0 < P := by linarith
  have hP1 : P ≤ 1 := D.Pr_le_one _
  have h1 := hajek_treated_lead_le_expo clus a α τ φ₁ φ₀ p hp0 hp1 M hα hτ hφ₁ hφ₀ ha hU s hs0 hs
  have h0 := hajek_control_lead_le_expo clus a α τ φ₁ φ₀ p hp0 hp1 M hα hτ hφ₁ hφ₀ ha hU s hs0 hs
  have hmeans : |D.E (fun z => treatedMean clus μ z - controlMean clus μ z)
      - D.E (tauHat p clus μ) - hajekLeadExpo clus a α τ φ₁ φ₀ p| ≤ rem1 + rem0 := by
    rw [← lead_linearOutcomeW clus a α τ φ₁ φ₀ p hp0 hp1 hU, FiniteDesign.E_sub,
      E_tauHat_eq_ratios clus μ p hp0 hp1 hU]
    unfold hajekLeadGen
    calc _ = |(D.E (treatedMean clus μ) - D.E (armTot1 clus μ) / D.E (armCnt1 clus)
            - ratioLead D (armTot1 clus μ) (armCnt1 clus))
          - (D.E (controlMean clus μ) - D.E (armTot0 clus μ) / D.E (armCnt0 clus)
            - ratioLead D (armTot0 clus μ) (armCnt0 clus))| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h0)
  have hdim := abs_E_dim_sub_le clus μ D (3 * M) (by linarith) hY
  have hcond := abs_condE_dim_sub_le clus μ D (3 * M) (by linarith) hY hP
  have hfrac : 2 * (3 * M) * (1 - P) / P ≤ 2 * (3 * M) * q / (1 - q) := by
    rw [div_le_div_iff₀ hP (by linarith)]
    nlinarith
  calc _ = |(condE D (BothArms clus) (dim clus μ) - D.E (dim clus μ))
          + (D.E (dim clus μ) - D.E (fun z => treatedMean clus μ z - controlMean clus μ z))
          + (D.E (fun z => treatedMean clus μ z - controlMean clus μ z) - D.E (tauHat p clus μ)
            - hajekLeadExpo clus a α τ φ₁ φ₀ p)| := by congr 1; ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (condE D (BothArms clus) (dim clus μ) - D.E (dim clus μ))
        (D.E (dim clus μ) - D.E (fun z => treatedMean clus μ z - controlMean clus μ z))
      nlinarith

/-- The [constant of one arm's `O(1/n²)` remainder under linear exposure](goal),
`M((7σ² + 2σ⁴) s²/π³ + (13σ² s³ + 39σ⁴ s² + 6σ⁴ s³)/π⁴)`, for [`σ²`](hyp:σ2), [arm
probability](hyp:π), [coefficient bound](hyp:M) and [cluster size bound](hyp:s). -/
noncomputable def expoArmConst (σ2 π M s : ℝ) : ℝ :=
  M * ((7 * σ2 + 2 * σ2 ^ 2) * s ^ 2 / π ^ 3
    + (13 * σ2 * s ^ 3 + 39 * σ2 ^ 2 * s ^ 2 + 6 * σ2 ^ 2 * s ^ 3) / π ^ 4)

/-- The [constant of the `O(1/K²)` remainder under linear exposure](goal), both arms, for
[treatment probability `p`](hyp:p), [coefficient bound `M`](hyp:M) and [cluster size bound
`s`](hyp:s). -/
noncomputable def expoConst (p M s : ℝ) : ℝ :=
  expoArmConst (p * (1 - p)) p M s + expoArmConst (p * (1 - p)) (1 - p) M s

/-- One arm's remainder is [at most `expoArmConst/n²`](goal) when [`S₂ ≤ s n` and `S₄ ≤ s³
n`](hyp:h2,h4). -/
lemma quadArmRem_le_expo (σ2 π n s M S2 S4 : ℝ) (hσ : 0 ≤ σ2) (hπ : 0 < π) (hn : 1 ≤ n)
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hS2 : 0 ≤ S2) (h2 : S2 ≤ s * n) (h4 : S4 ≤ s ^ 3 * n) :
    quadArmRem σ2 (π * n) s (7 * M * n) (M * n) (6 * M) S2 S4
      ≤ expoArmConst σ2 π M s / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hnn : n ≤ n ^ 2 := by nlinarith
  unfold quadArmRem
  have t1 : (σ2 * s ^ 2 * (7 * M * n) + 2 * σ2 ^ 2 * s ^ 2 * (M * n)) / (π * n) ^ 3
      = M * ((7 * σ2 + 2 * σ2 ^ 2) * s ^ 2) / (π ^ 3 * n ^ 2) := by
    field_simp
  have n2 : σ2 * s ^ 3 * (7 * M * n) + 3 * σ2 ^ 2 * s * (7 * M * n) * S2
      + 6 * σ2 ^ 2 * s ^ 3 * (M * n)
      ≤ M * (7 * σ2 * s ^ 3 + 21 * σ2 ^ 2 * s ^ 2 + 6 * σ2 ^ 2 * s ^ 3) * n ^ 2 := by
    have a1 : 7 * σ2 * s ^ 3 * M * n ≤ 7 * σ2 * s ^ 3 * M * n ^ 2 :=
      mul_le_mul_of_nonneg_left hnn (by positivity)
    have a2 : 21 * σ2 ^ 2 * s * M * n * S2 ≤ 21 * σ2 ^ 2 * s * M * n * (s * n) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have a3 : 6 * σ2 ^ 2 * s ^ 3 * M * n ≤ 6 * σ2 ^ 2 * s ^ 3 * M * n ^ 2 :=
      mul_le_mul_of_nonneg_left hnn (by positivity)
    nlinarith
  have n3 : 6 * M * (σ2 * S4 + 3 * σ2 ^ 2 * S2 ^ 2)
      ≤ 6 * M * (σ2 * s ^ 3 + 3 * σ2 ^ 2 * s ^ 2) * n ^ 2 := by
    have a1 : σ2 * S4 ≤ σ2 * (s ^ 3 * n ^ 2) :=
      mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left hnn (by positivity))) hσ
    have a2 : S2 ^ 2 ≤ (s * n) ^ 2 := pow_le_pow_left₀ hS2 h2 2
    have a3 : 3 * σ2 ^ 2 * S2 ^ 2 ≤ 3 * σ2 ^ 2 * (s * n) ^ 2 :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    have : σ2 * S4 + 3 * σ2 ^ 2 * S2 ^ 2 ≤ (σ2 * s ^ 3 + 3 * σ2 ^ 2 * s ^ 2) * n ^ 2 := by
      nlinarith
    nlinarith
  have hd4 : 0 < (π * n) ^ 4 := by positivity
  have t2 := div_le_div_of_nonneg_right n2 hd4.le
  have t3 := div_le_div_of_nonneg_right n3 hd4.le
  have e2 : M * (7 * σ2 * s ^ 3 + 21 * σ2 ^ 2 * s ^ 2 + 6 * σ2 ^ 2 * s ^ 3) * n ^ 2 / (π * n) ^ 4
      = M * (7 * σ2 * s ^ 3 + 21 * σ2 ^ 2 * s ^ 2 + 6 * σ2 ^ 2 * s ^ 3) / (π ^ 4 * n ^ 2) := by
    field_simp
  have e3 : 6 * M * (σ2 * s ^ 3 + 3 * σ2 ^ 2 * s ^ 2) * n ^ 2 / (π * n) ^ 4
      = 6 * M * (σ2 * s ^ 3 + 3 * σ2 ^ 2 * s ^ 2) / (π ^ 4 * n ^ 2) := by
    field_simp
  have e : M * ((7 * σ2 + 2 * σ2 ^ 2) * s ^ 2) / (π ^ 3 * n ^ 2)
      + M * (7 * σ2 * s ^ 3 + 21 * σ2 ^ 2 * s ^ 2 + 6 * σ2 ^ 2 * s ^ 3) / (π ^ 4 * n ^ 2)
      + 6 * M * (σ2 * s ^ 3 + 3 * σ2 ^ 2 * s ^ 2) / (π ^ 4 * n ^ 2)
      = expoArmConst σ2 π M s / n ^ 2 := by
    unfold expoArmConst
    field_simp
    ring
  rw [t1, ← e]
  rw [e2] at t2
  rw [e3] at t3
  linarith

omit [DecidableEq U] in
/-- **The remainder is `O(1/K²)` under linear exposure.** With [`|αᵢ|, |τᵢ|, |φ₁|, |φ₀| ≤
M`](hyp:hα,hτ,hφ₁,hφ₀), [weights of absolute row sums at most one](hyp:ha), [a nonempty
population](hyp:hU), [clusters of at most `s` units](hyp:hs) and [`q < 1`](hyp:hq), [`E[DIM |
both arms nonempty]` is `E τ̂_HT + hajekLeadExpo` up to `expoConst p M s / K'²` plus the
exponentially small `3M q + 6M q/(1 − q)`](goal), where `K'` is the number of nonempty
clusters. -/
theorem hajek_dim_lead_le_div_K_sq_expo (M : ℝ) (hα : ∀ i, |α i| ≤ M) (hτ : ∀ i, |τ i| ≤ M)
    (hφ₁ : |φ₁| ≤ M) (hφ₀ : |φ₀| ≤ M) (ha : ∀ i, ∑ j, |a i j| ≤ 1)
    (hU : 0 < Fintype.card U) (s : ℕ) (hs : ∀ c, clusterSize clus c ≤ s)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus (linearOutcomeW a α τ φ₁ φ₀))
        - (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linearOutcomeW a α τ φ₁ φ₀))
        - hajekLeadExpo clus a α τ φ₁ φ₀ p|
      ≤ expoConst p M s / ((univ.image clus).card : ℝ) ^ 2
        + 3 * M * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
        + 2 * (3 * M) * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
          / (1 - ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)) := by
  have hn : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast hU
  have h1p : 0 < 1 - p := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ₁
  have hK : 0 < (univ.image clus).card := by
    obtain ⟨i⟩ : Nonempty U := Fintype.card_pos_iff.mp hU
    exact Finset.card_pos.mpr ⟨clus i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hKn : ((univ.image clus).card : ℝ) ≤ Fintype.card U := by
    exact_mod_cast (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
  have hK' : (0 : ℝ) < (univ.image clus).card := by exact_mod_cast hK
  set nn : C → ℝ := fun c => (clusterSize clus c : ℝ)
  have hnn : ∀ c, 0 ≤ nn c := fun c => Nat.cast_nonneg _
  have hns : ∀ c, nn c ≤ s := fun c => by simp only [nn]; exact_mod_cast hs c
  have hsum1 : ∑ c, nn c = Fintype.card U := by
    have := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := clus)
      (fun _ _ => Finset.mem_univ _)
    simp only [nn, clusterSize]
    exact_mod_cast this.symm
  have hS2 : 0 ≤ ∑ c, nn c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have h2 : ∑ c, nn c ^ 2 ≤ s * Fintype.card U := by
    rw [← hsum1, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => by nlinarith [hnn c, hns c]
  have h4 : ∑ c, nn c ^ 4 ≤ (s : ℝ) ^ 3 * Fintype.card U := by
    rw [← hsum1, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have : nn c ^ 3 ≤ (s : ℝ) ^ 3 := pow_le_pow_left₀ (hnn c) (hns c) 3
    have := hnn c
    nlinarith
  have hs2 := sigma2_pos p hp0 hp1
  have r1 := quadArmRem_le_expo (p * (1 - p)) p (Fintype.card U) s M _ _ hs2.le hp0 hn hM
    (Nat.cast_nonneg _) hS2 h2 h4
  have r0 := quadArmRem_le_expo (p * (1 - p)) (1 - p) (Fintype.card U) s M _ _ hs2.le h1p hn hM
    (Nat.cast_nonneg _) hS2 h2 h4
  have hmain := hajek_dim_lead_le_expo clus a α τ φ₁ φ₀ p hp0 hp1 M hα hτ hφ₁ hφ₀ ha hU s
    (Nat.cast_nonneg _) hns hq
  have hc0 : 0 ≤ expoConst p M s := by
    unfold expoConst expoArmConst
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    positivity
  have hnK : expoConst p M s / (Fintype.card U : ℝ) ^ 2
      ≤ expoConst p M s / ((univ.image clus).card : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hc0 (by positivity) (pow_le_pow_left₀ hK'.le hKn 2)
  have hsum : expoArmConst (p * (1 - p)) p M s / (Fintype.card U : ℝ) ^ 2
      + expoArmConst (p * (1 - p)) (1 - p) M s / (Fintype.card U : ℝ) ^ 2
      = expoConst p M s / (Fintype.card U : ℝ) ^ 2 := by
    unfold expoConst; ring
  linarith

/-- **The library's model: Hájek's total bias under linear exposure.** For `linearOutcome` on [a
graph](hyp:G) with [`|αᵢ|, |τ|, |φ₁|, |φ₀| ≤ M`](hyp:hα,hτ,hφ₁,hφ₀), [a nonempty
population](hyp:hU), [clusters of at most `s` units](hyp:hs) and [`q < 1`](hyp:hq), [`E[DIM | both
arms nonempty]` is the GATE `− (φ₁(1 − p) + φ₀ p) b_n + hajekLeadExpo` up to `expoConst p M s/K'²
+ 3M q + 6M q/(1 − q)`](goal): the HT interference bias plus the ratio term, with an `O(1/K²)`
remainder. -/
theorem hajek_dim_linearOutcome_le_div_K_sq (G : Graph U) (τd : ℝ) (M : ℝ)
    (hα : ∀ i, |α i| ≤ M) (hτ : |τd| ≤ M) (hφ₁ : |φ₁| ≤ M) (hφ₀ : |φ₀| ≤ M)
    (hU : 0 < Fintype.card U) (s : ℕ) (hs : ∀ c, clusterSize clus c ≤ s)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus (linearOutcome G α τd φ₁ φ₀))
        - (gate (linearOutcome G α τd φ₁ φ₀) - (φ₁ * (1 - p) + φ₀ * p) * G.bn clus)
        - hajekLeadExpo clus G.shareW α (fun _ => τd) φ₁ φ₀ p|
      ≤ expoConst p M s / ((univ.image clus).card : ℝ) ^ 2
        + 3 * M * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
        + 2 * (3 * M) * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
          / (1 - ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)) := by
  have hb := bias_linearOutcome G clus α τd φ₁ φ₀ p hp0 hp1
  rw [show gate (linearOutcome G α τd φ₁ φ₀) - (φ₁ * (1 - p) + φ₀ * p) * G.bn clus
      = (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linearOutcome G α τd φ₁ φ₀)) by
    linarith, linearOutcome_eq_linearOutcomeW]
  exact hajek_dim_lead_le_div_K_sq_expo clus G.shareW α (fun _ => τd) φ₁ φ₀ p hp0 hp1 M hα
    (fun _ => hτ) hφ₁ hφ₀ (sum_abs_shareW_le G) hU s hs hq

omit [DecidableEq U] in
include hp0 hp1 in
/-- **The leading term is `O(1/n)`.** With [`|αᵢ|, |τᵢ|, |φ₁|, |φ₀| ≤ M`](hyp:hα,hτ,hφ₁,hφ₀),
[weights of absolute row sums at most one](hyp:ha), [a nonempty population](hyp:hU) and [clusters
of at most `s` units](hyp:hs0,hs), [`|hajekLeadExpo| ≤ 7Mσ² s (1/p² + 1/(1 − p)²)/n`](goal),
`σ² = p(1 − p)`, and `n ≥ K'`. So the `O(1/K²)` remainder of
`hajek_dim_lead_le_div_K_sq_expo` is of smaller order than this bound on the leading term. -/
theorem abs_hajekLeadExpo_le (M : ℝ) (hα : ∀ i, |α i| ≤ M) (hτ : ∀ i, |τ i| ≤ M)
    (hφ₁ : |φ₁| ≤ M) (hφ₀ : |φ₀| ≤ M) (ha : ∀ i, ∑ j, |a i j| ≤ 1)
    (hU : 0 < Fintype.card U) (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ k, (clusterSize clus k : ℝ) ≤ s) :
    |hajekLeadExpo clus a α τ φ₁ φ₀ p|
      ≤ 7 * M * (p * (1 - p)) * s * (1 / p ^ 2 + 1 / (1 - p) ^ 2) / Fintype.card U := by
  set D := design (C := C) p hp0.le hp1.le
  set μ := linearOutcomeW a α τ φ₁ φ₀
  set n := (Fintype.card U : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hU
  have h1p : 0 < 1 - p := by linarith
  have hσ := sigma2_pos p hp0 hp1
  have hM : 0 ≤ M := (abs_nonneg _).trans hφ₁
  have hY : ∀ i d, |μ i d| ≤ 3 * M := abs_linearOutcomeW_le a α τ φ₁ φ₀ M hα hτ hφ₁ hφ₀ ha
  have hE1 : D.E (armCnt1 clus) = p * n := E_armCnt1 clus p hp0 hp1
  have hE0 : D.E (armCnt0 clus) = (1 - p) * n := E_armCnt0 clus p hp0 hp1
  have hR1 : |D.E (armTot1 clus μ) / D.E (armCnt1 clus)| ≤ 3 * M :=
    abs_div_le_of_abs_le_mul (by linarith) (by rw [hE1]; positivity)
      ((abs_E_le_E D (abs_armTot1_le clus μ (3 * M) hY)).trans
        (le_of_eq (FiniteDesign.E_const_mul ..)))
  have hR0 : |D.E (armTot0 clus μ) / D.E (armCnt0 clus)| ≤ 3 * M :=
    abs_div_le_of_abs_le_mul (by linarith) (by rw [hE0]; positivity)
      ((abs_E_le_E D (abs_armTot0_le clus μ (3 * M) hY)).trans
        (le_of_eq (FiniteDesign.E_const_mul ..)))
  have hns : ∀ i, |(clusterSize clus (clus i) : ℝ)| ≤ s := fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hs _
  have hS : ∑ c, (clusterSize clus c : ℝ) ^ 2 = ∑ i, (clusterSize clus (clus i) : ℝ) :=
    (sum_clusterSize_comp clus).symm
  -- treated arm
  set R1 := D.E (armTot1 clus μ) / D.E (armCnt1 clus) with hR1def
  have b1 := sum_abs_lin1_sub_le clus a α τ φ₁ p hp0 hp1 M R1 hα hτ hφ₁ ha hR1
  have L1 : ratioLead D (armTot1 clus μ) (armCnt1 clus)
      = -(p * (1 - p)) * (∑ i, (lin1 clus a α τ φ₁ p i - R1) * (clusterSize clus (clus i) : ℝ))
        / (p * n) ^ 2 := by
    unfold ratioLead
    rw [← hR1def, var_armCnt1 clus p hp0 hp1, cov_armTot1_expo_lin clus a α τ φ₁ φ₀ p hp0 hp1,
      hS, hE1]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have a1 : |ratioLead D (armTot1 clus μ) (armCnt1 clus)|
      ≤ 7 * M * (p * (1 - p)) * s * (1 / p ^ 2) / n := by
    rw [L1, abs_div, abs_mul, abs_neg, abs_of_pos hσ,
      abs_of_pos (by positivity : (0 : ℝ) < (p * n) ^ 2)]
    have hsum := abs_sum_mul_le (fun i => lin1 clus a α τ φ₁ p i - R1)
      (fun i => (clusterSize clus (clus i) : ℝ)) s hns
    have : p * (1 - p) * |∑ i, (lin1 clus a α τ φ₁ p i - R1) * (clusterSize clus (clus i) : ℝ)|
        ≤ p * (1 - p) * (s * (7 * M * n)) :=
      mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left b1 hs0)) hσ.le
    calc _ ≤ p * (1 - p) * (s * (7 * M * n)) / (p * n) ^ 2 :=
          div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  -- control arm
  set R0 := D.E (armTot0 clus μ) / D.E (armCnt0 clus) with hR0def
  have b0 := sum_abs_lin0_add_le clus a α φ₀ p hp0 hp1 M R0 hα hφ₀ ha hR0
  have L0 : ratioLead D (armTot0 clus μ) (armCnt0 clus)
      = p * (1 - p) * (∑ i, (lin0 clus a α φ₀ p i + R0) * (clusterSize clus (clus i) : ℝ))
        / ((1 - p) * n) ^ 2 := by
    unfold ratioLead
    rw [← hR0def, var_armCnt0 clus p hp0 hp1, cov_armTot0_expo_lin clus a α τ φ₁ φ₀ p hp0 hp1,
      hS, hE0]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have a0 : |ratioLead D (armTot0 clus μ) (armCnt0 clus)|
      ≤ 7 * M * (p * (1 - p)) * s * (1 / (1 - p) ^ 2) / n := by
    rw [L0, abs_div, abs_mul, abs_of_pos hσ,
      abs_of_pos (by positivity : (0 : ℝ) < ((1 - p) * n) ^ 2)]
    have hsum := abs_sum_mul_le (fun i => lin0 clus a α φ₀ p i + R0)
      (fun i => (clusterSize clus (clus i) : ℝ)) s hns
    have : p * (1 - p) * |∑ i, (lin0 clus a α φ₀ p i + R0) * (clusterSize clus (clus i) : ℝ)|
        ≤ p * (1 - p) * (s * (7 * M * n)) :=
      mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left b0 hs0)) hσ.le
    calc _ ≤ p * (1 - p) * (s * (7 * M * n)) / ((1 - p) * n) ^ 2 :=
          div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  rw [← lead_linearOutcomeW clus a α τ φ₁ φ₀ p hp0 hp1 hU]
  unfold hajekLeadGen
  refine (abs_sub _ _).trans ((add_le_add a1 a0).trans (le_of_eq ?_))
  ring

end MainExpo

end ExperimentLib
