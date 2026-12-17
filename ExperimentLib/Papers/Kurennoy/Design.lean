module

public import ExperimentLib.Papers.Kurennoy.Setting
public import ExperimentLib.Statistics.DesignBased.Locality

/-!
# Design-level identities for EARL

Expectations under the product design of A1 of the weights `φ_a` times functions of the
configuration. These are the finite computations behind Theorem 3.2(b), Remark 1,
Proposition 3.1 and the moment identities of Section A.6.

## Main results

* `E_phi_mul_eq_gammaA`: if `f` is local to `D(a)` and additive (A2(i), A3), then
  `E[φ_a f] = μ_f(1,1) - μ_f(1,0)`; this is Remark 1 at the design level.
* `beta_two_eq_three_of_notMem`: under locality the coefficients of A3 satisfy
  `β_{r,2} = β_{r,3}` for `r ∉ D(a)`.
* `E_unalloc_mul_eq_zero`: `E[(1 - S_r) Z̃_r k] = 0` when `k` does not read `Z_r` on
  `{S_r = 0}` (the removal step (41)–(42) of the proof of Proposition 3.1).
* `phiC_eq`: `φ^c_a = q c(1) φ_a + c(0) φ^U_a`, the decomposition (39).
* `E_phi`, `E_phi_mul_Gsh`, `E_phi_mul_Fsh`: the moment identities (25).
-/

@[expose] public section

open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

section Design

variable {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)

/-- A statistic of one cell has the cell's expectation. -/
lemma des_E_single (r : R) (g : Bool × Bool → ℝ) :
    (des (R := R) x y hx0 hx1 hy0 hy1).E (fun c => g (c r)) = ∑ v, cellW x y v * g v :=
  FiniteDesign.E_prod_apply (α := fun _ : R => Bool × Bool)
    (fun _ : R => cellD x y hx0 hx1 hy0 hy1) r g

/-- Statistics of two different cells factor. -/
lemma des_E_two {r r' : R} (hr : r ≠ r') (g h : Bool × Bool → ℝ) :
    (des (R := R) x y hx0 hx1 hy0 hy1).E (fun c => g (c r) * h (c r')) =
      (∑ v, cellW x y v * g v) * ∑ v, cellW x y v * h v := by
  rw [← des_E_single hx0 hx1 hy0 hy1 r g, ← des_E_single hx0 hx1 hy0 hy1 r' h]
  refine E_mul_of_disjoint _ (S := {r}) (T := {r'}) (by simpa using hr) ?_ ?_
  · intro c c' hc; show g (c r) = g (c' r); rw [hc r (mem_singleton_self r)]
  · intro c c' hc; show h (c r') = h (c' r'); rw [hc r' (mem_singleton_self r')]

/-- Conditioning on one cell: `E[g] = ∑_v P(c_r = v) E[g(c with c_r = v)]`. -/
lemma des_E_condition (r : R) (g : Cfg R → ℝ) :
    (des (R := R) x y hx0 hx1 hy0 hy1).E g =
      ∑ v, cellW x y v * (des (R := R) x y hx0 hx1 hy0 hy1).E
        (fun c => g (Function.update c r v)) := by
  have hg : g = fun c => ∑ v, (if c r = v then (1 : ℝ) else 0) * g c := by
    funext c; simp
  conv_lhs => rw [hg]
  rw [FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun v _ => E_ind_mul_prod _ r v g

include hx0 hx1 hy0 hy1 in
/-- For an additive `f`, `μ_f(x, y) = ∑ᵣ E_{cell}[contrib_r]`. -/
lemma muA_of_additive {f : Cfg R → ℝ} {β : R → Fin 4 → ℝ}
    (hf : ∀ c, f c = ∑ r, contrib (β r) (c r)) :
    muA x y f = ∑ r, ∑ v, cellW x y v * contrib (β r) v := by
  have : muA x y f = (des (R := R) x y hx0 hx1 hy0 hy1).E f := rfl
  rw [this, FiniteDesign.E_congr _ hf, FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun r _ => des_E_single hx0 hx1 hy0 hy1 r _

end Design

/-- For an additive `f`, `γ_f = μ_f(1,1) - μ_f(1,0) = ∑ᵣ (β_{r,2} - β_{r,3})`. -/
lemma gammaA_of_additive {f : Cfg R → ℝ} {β : R → Fin 4 → ℝ}
    (hf : ∀ c, f c = ∑ r, contrib (β r) (c r)) : gammaA f = ∑ r, (β r 2 - β r 3) := by
  rw [gammaA, muA_of_additive zero_le_one le_rfl zero_le_one le_rfl hf,
    muA_of_additive zero_le_one le_rfl le_rfl zero_le_one hf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [cellW, contrib, Fintype.sum_prod_type, ind]

/-- Under locality (A2(i)), additive coefficients (A3) of a unit `r ∉ D(a)` satisfy
`β_{r,2} = β_{r,3}`: the treatment and control contributions of an unconnected unit agree. -/
lemma beta_two_eq_three_of_notMem {Da : Finset R} {f : Cfg R → ℝ} (hloc : IsLocal Da f)
    {β : R → Fin 4 → ℝ} (hf : ∀ c, f c = ∑ r, contrib (β r) (c r)) {r : R} (hr : r ∉ Da) :
    β r 2 = β r 3 := by
  set c₁ : Cfg R := fun _ => (true, true)
  set c₂ : Cfg R := Function.update c₁ r (true, false)
  have heq : f c₁ = f c₂ := hloc c₁ c₂ fun r' hr' => by
    have : r' ≠ r := fun h => hr (h ▸ hr')
    simp [c₂, Function.update_of_ne this]
  rw [hf, hf, Fintype.sum_eq_add_sum_compl r, Fintype.sum_eq_add_sum_compl r (fun r' => _)] at heq
  have hrest : ∑ r' ∈ {r}ᶜ, contrib (β r') (c₂ r') = ∑ r' ∈ {r}ᶜ, contrib (β r') (c₁ r') :=
    Finset.sum_congr rfl fun r' hr' => by
      rw [Finset.mem_compl, Finset.mem_singleton] at hr'
      simp [c₂, Function.update_of_ne hr']
  rw [hrest] at heq
  simp [c₂, c₁, contrib, ind] at heq
  linarith

variable {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)

/-- The design of A1 with rates `q, p`. -/
noncomputable abbrev dA1 : FiniteDesign (Cfg R) := des q p hq0.le hq1.le hp0.le hp1.le

include hq0 hp0 hp1 in
lemma cell_sum_wEarl_zt : ∑ v, cellW q p v * (wEarl q v.1 * zt p v.2) = 0 := by
  have : p * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' (by linarith)
  simp only [Fintype.sum_prod_type, cellW, wEarl, zt, ind, bw]
  simp
  field_simp
  ring

include hq0 hp0 hp1 in
lemma cell_sum_wEarl_zt_contrib (β : Fin 4 → ℝ) :
    ∑ v, cellW q p v * (wEarl q v.1 * zt p v.2 * contrib β v) = β 2 - β 3 := by
  have : 1 - p ≠ 0 := by linarith
  simp only [Fintype.sum_prod_type, cellW, wEarl, zt, ind, bw, contrib]
  simp
  field_simp
  ring

include hq0 hq1 hp0 hp1 in
/-- `E[φ_a f] = ∑_{r ∈ D(a)} (β_{r,2} - β_{r,3})` for an additive `f`. -/
lemma E_phi_mul_additive (D : A → Finset R) (a : A) {f : Cfg R → ℝ} {β : R → Fin 4 → ℝ}
    (hf : ∀ c, f c = ∑ r, contrib (β r) (c r)) :
    (dA1 hq0 hq1 hp0 hp1).E (fun c => phi q p D a c * f c) = ∑ r ∈ D a, (β r 2 - β r 3) := by
  have hpt : ∀ c, phi q p D a c * f c = ∑ r ∈ D a, ∑ r', (wEarl q (c r).1 * zt p (c r).2) *
      contrib (β r') (c r') := by
    intro c
    rw [hf, phi, phiC, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [FiniteDesign.E_sum, Finset.sum_eq_single r]
  · rw [des_E_single (g := fun v => wEarl q v.1 * zt p v.2 * contrib (β r) v)]
    exact cell_sum_wEarl_zt_contrib hq0 hp0 hp1 (β r)
  · intro r' _ hr'
    rw [des_E_two _ _ _ _ (Ne.symm hr') (fun v => wEarl q v.1 * zt p v.2)
      (fun v => contrib (β r') v), cell_sum_wEarl_zt hq0 hp0 hp1, zero_mul]
  · simp

include hq0 hq1 hp0 hp1 in
/-- **Remark 1, design level.** If `f` reads only `D(a)` (A2(i)) and is additive (A3), then
`E[φ_a f] = μ_f(1,1) - μ_f(1,0)`. -/
theorem E_phi_mul_eq_gammaA (D : A → Finset R) (a : A) {f : Cfg R → ℝ}
    (hloc : IsLocal (D a) f) (hadd : Additive f) :
    (dA1 hq0 hq1 hp0 hp1).E (fun c => phi q p D a c * f c) = gammaA f := by
  obtain ⟨β, hf⟩ := hadd
  rw [E_phi_mul_additive hq0 hq1 hp0 hp1 D a hf, gammaA_of_additive hf]
  refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
  rw [beta_two_eq_three_of_notMem hloc hf hr, sub_self]

include hq0 hq1 hp0 hp1 in
/-- **The removal step of Proposition 3.1.** If `k` does not read `Z_r` on `{S_r = 0}`, then
`E[(1 - S_r) Z̃_r k] = 0`. -/
theorem E_unalloc_mul_eq_zero (r : R) (k : Cfg R → ℝ)
    (hk : ∀ c, k (Function.update c r (false, true)) = k (Function.update c r (false, false))) :
    (dA1 hq0 hq1 hp0 hp1).E (fun c => (1 - ind (c r).1) * zt p (c r).2 * k c) = 0 := by
  have hp : p * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' (by linarith)
  have h1p : 1 - p ≠ 0 := by linarith
  rw [des_E_condition _ _ _ _ r]
  set E := (dA1 hq0 hq1 hp0 hp1 (R := R)).E
  have hF : ∀ b : Bool, E (fun c => (1 - ind (Function.update c r (false, b) r).1) *
      zt p (Function.update c r (false, b) r).2 * k (Function.update c r (false, b))) =
      zt p b * E (fun c => k (Function.update c r (false, false))) := by
    intro b; rw [← FiniteDesign.E_const_mul]
    refine FiniteDesign.E_congr _ fun c => ?_
    cases b <;> simp [ind, hk]
  have hT : ∀ b : Bool, E (fun c => (1 - ind (Function.update c r (true, b) r).1) *
      zt p (Function.update c r (true, b) r).2 * k (Function.update c r (true, b))) = 0 := by
    intro b; simp [ind, E]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [hF, hF, hT, hT]
  simp only [cellW, bw_true, bw_false, zt, ind, if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

/-- **Decomposition (39).** `c(s) = q c(1) · s/q + c(0)(1 - s)`, so
`φ^c_a = q c(1) φ_a + c(0) φ^U_a`. -/
lemma phiC_eq (hq : q ≠ 0) (w : Bool → ℝ) (D : A → Finset R) (a : A) (c : Cfg R) :
    phiC w p D a c = q * w true * phi q p D a c + w false * phiU p D a c := by
  simp only [phi, phiU, phiC, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases (c r).1 <;> simp [wEarl, ind] <;> field_simp

/-- The estimator form of (39): `τ̂_c = q c(1) τ̂_EARL + c(0) τ̂_U`. -/
lemma estC_eq (hq : q ≠ 0) (w : Bool → ℝ) (D : A → Finset R) (c : Cfg R) (y : A → ℝ) :
    estC w p D c y = q * w true * earl q p D c y + w false * tauU p D c y := by
  simp only [earl, tauU, estC, phiC_eq hq w D, add_mul, Finset.sum_add_distrib, mul_add]
  simp only [phi, phiU, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring

/-! ### The shares `G_a`, `F_a` -/

/-- The A3 coefficients of `G_a`: `β_{r,0} = -β_{r,1} = |D(a)|⁻¹` on `D(a)`. -/
noncomputable def betaG (D : A → Finset R) (a : A) (r : R) : Fin 4 → ℝ :=
  if r ∈ D a then ![((D a).card : ℝ)⁻¹, -((D a).card : ℝ)⁻¹, 0, 0] else 0

/-- The A3 coefficients of `F_a`: `β_{r,2} = |D(a)|⁻¹` on `D(a)`. -/
noncomputable def betaF (D : A → Finset R) (a : A) (r : R) : Fin 4 → ℝ :=
  if r ∈ D a then ![0, 0, ((D a).card : ℝ)⁻¹, 0] else 0

lemma Gsh_eq_sum (D : A → Finset R) (a : A) (c : Cfg R) :
    Gsh D a c = ∑ r, contrib (betaG D a r) (c r) := by
  rw [Gsh, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (D a))]
  · refine Finset.sum_congr rfl fun r hr => ?_
    simp [betaG, hr, contrib]; ring
  · intro r _ hr; simp [betaG, hr, contrib]

lemma Fsh_eq_sum (D : A → Finset R) (a : A) (c : Cfg R) :
    Fsh D a c = ∑ r, contrib (betaF D a r) (c r) := by
  rw [Fsh, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (D a))]
  · refine Finset.sum_congr rfl fun r hr => ?_
    simp [betaF, hr, contrib]
  · intro r _ hr; simp [betaF, hr, contrib]

/-- `G_a` is additive (A3). -/
lemma Gsh_additive (D : A → Finset R) (a : A) : Additive (Gsh D a) :=
  ⟨_, Gsh_eq_sum D a⟩

/-- `F_a` is additive (A3). -/
lemma Fsh_additive (D : A → Finset R) (a : A) : Additive (Fsh D a) :=
  ⟨_, Fsh_eq_sum D a⟩

/-- `G_a` reads only `D(a)`. -/
lemma Gsh_isLocal (D : A → Finset R) (a : A) : IsLocal (D a) (Gsh D a) := fun c c' h => by
  simp only [Gsh]; congr 1; exact Finset.sum_congr rfl fun r hr => by rw [h r hr]

/-- `F_a` reads only `D(a)`. -/
lemma Fsh_isLocal (D : A → Finset R) (a : A) : IsLocal (D a) (Fsh D a) := fun c c' h => by
  simp only [Fsh]; congr 1; exact Finset.sum_congr rfl fun r hr => by rw [h r hr]

/-- `φ_a` reads only `D(a)`. -/
lemma phi_isLocal (D : A → Finset R) (a : A) : IsLocal (D a) (phi q p D a) := fun c c' h => by
  simp only [phi, phiC]; exact Finset.sum_congr rfl fun r hr => by rw [h r hr]

/-- `γ(G_a) = 0`: full allocation covers every connection under treatment and control. -/
lemma gammaA_Gsh (D : A → Finset R) (a : A) : gammaA (Gsh D a) = 0 := by
  rw [gammaA_of_additive (Gsh_eq_sum D a)]
  exact Finset.sum_eq_zero fun r _ => by by_cases hr : r ∈ D a <;> simp [betaG, hr]

/-- `γ(F_a) = 1` for a non-isolated unit and `0` for an isolated one. -/
lemma gammaA_Fsh (D : A → Finset R) (a : A) :
    gammaA (Fsh D a) = if (D a).Nonempty then 1 else 0 := by
  rw [gammaA_of_additive (Fsh_eq_sum D a), ← Finset.sum_subset (Finset.subset_univ (D a))]
  · simp only [betaF]
    rw [Finset.sum_congr rfl fun r hr => by rw [if_pos hr]]
    simp only [Matrix.cons_val, sub_zero, Finset.sum_const, nsmul_eq_mul]
    split_ifs with h
    · exact mul_inv_cancel₀ (by exact_mod_cast h.card_pos.ne')
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · intro r _ hr; simp [betaF, hr]

/-! ### The moment identities (25) -/

include hq0 hq1 hp0 hp1 in
/-- `E[φ_a] = 0`. -/
lemma E_phi (D : A → Finset R) (a : A) : (dA1 hq0 hq1 hp0 hp1).E (phi q p D a) = 0 := by
  have : phi q p D a = fun c => ∑ r ∈ D a, wEarl q (c r).1 * zt p (c r).2 := rfl
  rw [this, FiniteDesign.E_sum]
  exact Finset.sum_eq_zero fun r _ => by
    rw [des_E_single (g := fun v => wEarl q v.1 * zt p v.2)]
    exact cell_sum_wEarl_zt hq0 hp0 hp1

include hq0 hq1 hp0 hp1 in
/-- `E[φ_a G_a] = 0`. -/
lemma E_phi_mul_Gsh (D : A → Finset R) (a : A) :
    (dA1 hq0 hq1 hp0 hp1).E (fun c => phi q p D a c * Gsh D a c) = 0 := by
  rw [E_phi_mul_eq_gammaA hq0 hq1 hp0 hp1 D a (Gsh_isLocal D a) (Gsh_additive D a),
    gammaA_Gsh]

include hq0 hq1 hp0 hp1 in
/-- `E[φ_a F_a] = 1` for a non-isolated unit. -/
lemma E_phi_mul_Fsh (D : A → Finset R) {a : A} (ha : (D a).Nonempty) :
    (dA1 hq0 hq1 hp0 hp1).E (fun c => phi q p D a c * Fsh D a c) = 1 := by
  rw [E_phi_mul_eq_gammaA hq0 hq1 hp0 hp1 D a (Fsh_isLocal D a) (Fsh_additive D a),
    gammaA_Fsh, if_pos ha]

end ExperimentLib.Kurennoy
