module

public import ExperimentLib.Core.Model.Bipartite
public import ExperimentLib.ForMathlib.MeasureTheory.Integral.FiberAverage
public import ExperimentLib.Statistics.DesignBased.ProductCoordinate
public import Mathlib.Probability.Independence.Basic

/-!
# The setting of Kurennoy's EARL paper

Kurennoy (2026), "EARL: Exposure- and Allocation-Reweighted Linear Estimator for Bipartite
Experiments with Partial Assignment", arXiv:2609.31022v1, Section 2.

Randomisation units `R` and analysis units `A` are joined by a bipartite graph, given by the
neighbourhoods `D a ⊆ R`. Each randomisation unit `r` is allocated to the experiment (`S_r`) and,
if allocated, assigned to treatment (`Z_r`). We record the pair `(S_r, Z_r)` as one cell of a
configuration `c : R → Bool × Bool`.

## Main definitions

Design level (functions of a configuration):
* `bw`, `wt`, `cellD`, `des`: the Bernoulli masses, the product weight
  `∏ᵣ x^{sᵣ}(1-x)^{1-sᵣ} y^{zᵣ}(1-y)^{1-zᵣ}` of eq. (2), and the product design.
* `zt`, `phiC`, `phi`, `phiU`, `estC`, `earl`, `tauU`, `tauDrop`: the weights and the class of
  linear reweighting estimators of eq. (11), with EARL (eq. (9)), `τ̂_U` and `τ̂_drop` (eq. (10)).
* `Gsh`, `Fsh`: the allocation coverage `G_a` and the joint coverage-exposure `F_a`.
* `muA`, `muBar`, `gate`: the response surface `μ_a(x, y)` (eq. (2)), its average (eq. (3)) and
  the GATE (eq. (4)), for a conditional-mean function `e`.
* `IsLocal`, `ExclWouldBe`, `Assumption2`, `Additive`, `Assumption3`, `Assumption3Star`:
  Assumptions A2, A3 and A3* as conditions on `e`.

Probability level:
* `cfg`: the random configuration `ω ↦ ((S_r ω, Z_r ω))_r`.
* `Assumption1`: Assumption A1, literally (iid Bernoulli allocation and assignment, `S ⊥ Z`).
* `condMean`, `eOf`: `E[f | S = s, Z = z]` as the average over the event, and `e_a = E[Y_a | S, Z]`.
* `Assumption4`, `Assumption4Star`: Assumptions A4 and A4*.

## Main results

* `measureReal_cfg_preimage`: under A1, `P(S = s, Z = z) = wt q p c`.
* `integral_comp_mul_eq_E`: under A1, `E[g(S, Z) f] = ∑_c P(c) g(c) E[f | c]`, the design
  expectation of `g · E[f | ·]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Causalean.Experimentation.DesignBased
open scoped ENNReal

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

/-- A configuration: cell `c r = (s_r, z_r)` records whether randomisation unit `r` is allocated
and whether it is (or would be) assigned to treatment. -/
abbrev Cfg (R : Type*) := R → Bool × Bool

/-- The Bernoulli mass `x^b (1 - x)^{1-b}` (with `0⁰ = 1`). -/
def bw (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

@[simp] lemma bw_true (x : ℝ) : bw x true = x := rfl
@[simp] lemma bw_false (x : ℝ) : bw x false = 1 - x := rfl

lemma bw_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (b : Bool) : 0 ≤ bw x b := by
  cases b <;> simp [bw] <;> linarith

/-- The mass of one cell under allocation rate `x` and treatment rate `y`. -/
def cellW (x y : ℝ) (v : Bool × Bool) : ℝ := bw x v.1 * bw y v.2

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-- The product weight `∏ᵣ x^{sᵣ}(1-x)^{1-sᵣ} y^{zᵣ}(1-y)^{1-zᵣ}` of eq. (2). -/
def wt (x y : ℝ) (c : Cfg R) : ℝ := ∏ r, cellW x y (c r)

/-- The design of one cell: allocation `Bernoulli(x)` independent of assignment
`Bernoulli(y)`. -/
def cellD (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    FiniteDesign (Bool × Bool) where
  p := cellW x y
  p_nonneg v := mul_nonneg (bw_nonneg hx0 hx1 _) (bw_nonneg hy0 hy1 _)
  p_sum := by simp [cellW, bw, Fintype.sum_prod_type]; ring

/-- The design of Assumption A1 with rates `x, y`: independent cells. -/
def des (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    FiniteDesign (Cfg R) :=
  prodDesign fun _ => cellD x y hx0 hx1 hy0 hy1

lemma des_p (x y : ℝ) (hx0 hx1 hy0 hy1) (c : Cfg R) :
    (des x y hx0 hx1 hy0 hy1).p c = wt x y c := rfl

lemma des_E (x y : ℝ) (hx0 hx1 hy0 hy1) (f : Cfg R → ℝ) :
    (des x y hx0 hx1 hy0 hy1).E f = ∑ c, wt x y c * f c := rfl

/-! ### Weights and estimators -/

/-- The standardised assignment `Z̃ = (Z - p)/(p(1 - p))` (appendix, eq. (23)). -/
noncomputable def zt (p : ℝ) (b : Bool) : ℝ := (ind b - p) / (p * (1 - p))

/-- The weight of analysis unit `a` in the class (11): `∑_{r ∈ D(a)} w(S_r) Z̃_r`, for an
allocation weight `w : {0, 1} → ℝ` (the paper's `c`). -/
noncomputable def phiC (w : Bool → ℝ) (p : ℝ) (D : A → Finset R) (a : A) (c : Cfg R) : ℝ :=
  ∑ r ∈ D a, w (c r).1 * zt p (c r).2

/-- The EARL allocation weight `c(s) = s/q`. -/
noncomputable def wEarl (q : ℝ) (b : Bool) : ℝ := ind b / q

/-- The EARL weight `φ_a = ∑_{r ∈ D(a)} (S_r/q) Z̃_r` (eq. (17)). -/
noncomputable def phi (q p : ℝ) (D : A → Finset R) (a : A) (c : Cfg R) : ℝ :=
  phiC (wEarl q) p D a c

/-- The weight of `τ̂_U`: `∑_{r ∈ D(a)} (1 - S_r) Z̃_r`. -/
noncomputable def phiU (p : ℝ) (D : A → Finset R) (a : A) (c : Cfg R) : ℝ :=
  phiC (fun b => 1 - ind b) p D a c

/-- The linear reweighting estimator `τ̂_c` of eq. (11), for outcomes `y`. -/
noncomputable def estC (w : Bool → ℝ) (p : ℝ) (D : A → Finset R) (c : Cfg R) (y : A → ℝ) : ℝ :=
  (1 / (Fintype.card A : ℝ)) * ∑ a, phiC w p D a c * y a

/-- The EARL estimator, eq. (9). -/
noncomputable def earl (q p : ℝ) (D : A → Finset R) (c : Cfg R) (y : A → ℝ) : ℝ :=
  estC (wEarl q) p D c y

/-- The estimator `τ̂_U` of Proposition 3.1, built from the unassigned connections. -/
noncomputable def tauU (p : ℝ) (D : A → Finset R) (c : Cfg R) (y : A → ℝ) : ℝ :=
  estC (fun b => 1 - ind b) p D c y

/-- The reduced-graph ERL estimator `τ̂_drop` of eq. (10). -/
noncomputable def tauDrop (p : ℝ) (D : A → Finset R) (c : Cfg R) (y : A → ℝ) : ℝ :=
  estC ind p D c y

/-- The allocation coverage `G_a`: the share of `D(a)` that participates (`0` if `D(a) = ∅`). -/
noncomputable def Gsh (D : A → Finset R) (a : A) (c : Cfg R) : ℝ :=
  ((D a).card : ℝ)⁻¹ * ∑ r ∈ D a, ind (c r).1

/-- The joint coverage-exposure `F_a`: the share of `D(a)` that participates and is treated
(eq. (16); `0` if `D(a) = ∅`). -/
noncomputable def Fsh (D : A → Finset R) (a : A) (c : Cfg R) : ℝ :=
  ((D a).card : ℝ)⁻¹ * ∑ r ∈ D a, ind (c r).1 * ind (c r).2

/-! ### The response surface and the GATE -/

/-- `μ_a(x, y) = ∑_{s, z} ∏ᵣ x^{sᵣ}(1-x)^{1-sᵣ} y^{zᵣ}(1-y)^{1-zᵣ} e_a(s, z)` (eq. (2)), for a
conditional-mean function `f = e_a`; defined for all real `x, y`. -/
def muA (x y : ℝ) (f : Cfg R → ℝ) : ℝ := ∑ c, wt x y c * f c

/-- `μ(x, y) = N⁻¹ ∑_a μ_a(x, y)` (eq. (3)). -/
noncomputable def muBar (x y : ℝ) (e : A → Cfg R → ℝ) : ℝ :=
  (1 / (Fintype.card A : ℝ)) * ∑ a, muA x y (e a)

/-- The unit-level effect `γ_a = μ_a(1, 1) - μ_a(1, 0)` (eq. (24)). -/
def gammaA (f : Cfg R → ℝ) : ℝ := muA 1 1 f - muA 1 0 f

/-- The global average treatment effect `GATE = N⁻¹ ∑_a (μ_a(1,1) - μ_a(1,0))` (eq. (4)). -/
noncomputable def gate (e : A → Cfg R → ℝ) : ℝ :=
  (1 / (Fintype.card A : ℝ)) * ∑ a, gammaA (e a)

/-- The second form of eq. (4): `GATE = μ(1, 1) - μ(1, 0)`. -/
lemma gate_eq_muBar (e : A → Cfg R → ℝ) : gate e = muBar 1 1 e - muBar 1 0 e := by
  simp only [gate, muBar, gammaA, Finset.sum_sub_distrib]; ring

/-! ### Assumptions on the conditional means -/

/-- **Assumption A2(i), locality.** `f` depends only on the cells of `Da = D(a)`. -/
def IsLocal (Da : Finset R) (f : Cfg R → ℝ) : Prop :=
  ∀ c c' : Cfg R, (∀ r ∈ Da, c r = c' r) → f c = f c'

/-- **Assumption A2(ii), exclusion of would-be assignments.** `f(s, z) = f(s, z')` whenever
`z_r = z'_r` for every `r ∈ Da` with `s_r = 1`. -/
def ExclWouldBe (Da : Finset R) (f : Cfg R → ℝ) : Prop :=
  ∀ c c' : Cfg R, (∀ r, (c r).1 = (c' r).1) → (∀ r ∈ Da, (c r).1 = true → (c r).2 = (c' r).2) →
    f c = f c'

/-- **Assumption A2** for the conditional means `e`. -/
def Assumption2 (D : A → Finset R) (e : A → Cfg R → ℝ) : Prop :=
  ∀ a, IsLocal (D a) (e a) ∧ ExclWouldBe (D a) (e a)

/-- The additive contribution `β₀ + β₁(1 - s) + β₂ s z + β₃ s(1 - z)` of one cell. -/
def contrib (β : Fin 4 → ℝ) (v : Bool × Bool) : ℝ :=
  β 0 + β 1 * (1 - ind v.1) + β 2 * (ind v.1 * ind v.2) + β 3 * (ind v.1 * (1 - ind v.2))

/-- **Assumption A3** for one unit: `f(s, z) = ∑ᵣ (β_{r,0} + β_{r,1}(1-s_r) + β_{r,2} s_r z_r +
β_{r,3} s_r(1-z_r))` for some coefficients. -/
def Additive (f : Cfg R → ℝ) : Prop :=
  ∃ β : R → Fin 4 → ℝ, ∀ c, f c = ∑ r, contrib (β r) (c r)

/-- **Assumption A3** for the conditional means `e`. -/
def Assumption3 (e : A → Cfg R → ℝ) : Prop := ∀ a, Additive (e a)

/-- **Assumption A3\***: `e_a = B₀ + B₁ G_a + B₂ F_a` for every `a`. -/
def Assumption3Star (D : A → Finset R) (e : A → Cfg R → ℝ) : Prop :=
  ∀ a, ∃ B : Fin 3 → ℝ, ∀ c, e a c = B 0 + B 1 * Gsh D a c + B 2 * Fsh D a c

/-! ### The probability space -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The random configuration `((S_r, Z_r))_r`. -/
def cfg (S Z : Ω → R → Bool) (ω : Ω) : Cfg R := fun r => (S ω r, Z ω r)

omit [Fintype R] [DecidableEq R] in
lemma cfg_preimage (S Z : Ω → R → Bool) (c : Cfg R) :
    cfg S Z ⁻¹' {c} = S ⁻¹' {fun r => (c r).1} ∩ Z ⁻¹' {fun r => (c r).2} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, cfg, funext_iff,
    Prod.ext_iff]
  exact ⟨fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩, fun h r => ⟨h.1 r, h.2 r⟩⟩

/-- **Assumption A1.** `S₁, …, S_M` iid `Bernoulli(q)`, `Z₁, …, Z_M` iid `Bernoulli(p)`, with
`q, p ∈ (0, 1)`, and `S ⊥ Z`. A `Bernoulli(q)` indicator is one with `P(S_r = 1) = q`. -/
structure Assumption1 (q p : ℝ) (P : Measure Ω) (S Z : Ω → R → Bool) : Prop where
  q_pos : 0 < q
  q_lt_one : q < 1
  p_pos : 0 < p
  p_lt_one : p < 1
  measS : ∀ r, Measurable fun ω => S ω r
  measZ : ∀ r, Measurable fun ω => Z ω r
  iIndepS : iIndepFun (fun r ω => S ω r) P
  iIndepZ : iIndepFun (fun r ω => Z ω r) P
  probS : ∀ r, P.real {ω | S ω r = true} = q
  probZ : ∀ r, P.real {ω | Z ω r = true} = p
  indepSZ : IndepFun S Z P

namespace Assumption1

variable {q p : ℝ} {P : Measure Ω} {S Z : Ω → R → Bool}

omit [DecidableEq R] in
lemma measurable_S (h : Assumption1 q p P S Z) : Measurable S := measurable_pi_iff.2 h.measS

omit [DecidableEq R] in
lemma measurable_Z (h : Assumption1 q p P S Z) : Measurable Z := measurable_pi_iff.2 h.measZ

omit [DecidableEq R] in
lemma measurable_cfg (h : Assumption1 q p P S Z) : Measurable (cfg S Z) :=
  measurable_pi_iff.2 fun r => (h.measS r).prodMk (h.measZ r)

/-- The design over cells at the rates of A1. -/
noncomputable def design (h : Assumption1 q p P S Z) : FiniteDesign (Cfg R) :=
  des q p h.q_pos.le h.q_lt_one.le h.p_pos.le h.p_lt_one.le

lemma design_E (h : Assumption1 q p P S Z) (f : Cfg R → ℝ) :
    h.design.E f = ∑ c, wt q p c * f c := rfl

omit [DecidableEq R] in
/-- A Bernoulli coordinate: `P(B = b) = bw x b`. -/
lemma measure_bool_eq [IsProbabilityMeasure P] {B : Ω → Bool} (hB : Measurable B) {x : ℝ}
    (hx : P.real {ω | B ω = true} = x) (b : Bool) :
    P (B ⁻¹' {b}) = ENNReal.ofReal (bw x b) := by
  have htrue : P (B ⁻¹' {true}) = ENNReal.ofReal x := by
    rw [← hx, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
  cases b
  · have hset : B ⁻¹' {false} = (B ⁻¹' {true})ᶜ := by ext ω; simp
    rw [hset, prob_compl_eq_one_sub (hB (measurableSet_singleton true)), htrue, bw_false,
      ENNReal.ofReal_sub _ (by rw [← hx]; exact measureReal_nonneg), ENNReal.ofReal_one]
  · exact htrue

omit [DecidableEq R] in
lemma measure_pi_bool_eq [IsProbabilityMeasure P] {B : Ω → R → Bool}
    (hB : ∀ r, Measurable fun ω => B ω r) (hind : iIndepFun (fun r ω => B ω r) P) {x : ℝ}
    (hx : ∀ r, P.real {ω | B ω r = true} = x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s : R → Bool) :
    P (B ⁻¹' {s}) = ENNReal.ofReal (∏ r, bw x (s r)) := by
  have hset : B ⁻¹' {s} = ⋂ r ∈ (Finset.univ : Finset R), (fun ω => B ω r) ⁻¹' {s r} := by
    ext ω; simp [funext_iff]
  rw [hset, hind.measure_inter_preimage_eq_mul _ (fun r _ => measurableSet_singleton (s r)),
    ENNReal.ofReal_prod_of_nonneg (fun r _ => bw_nonneg hx0 hx1 _)]
  exact Finset.prod_congr rfl fun r _ => measure_bool_eq (hB r) (hx r) (s r)

omit [DecidableEq R] in
/-- Under A1, `P(S = s, Z = z) = ∏ᵣ q^{sᵣ}(1-q)^{1-sᵣ} p^{zᵣ}(1-p)^{1-zᵣ}`. -/
lemma measureReal_cfg_preimage [IsProbabilityMeasure P] (h : Assumption1 q p P S Z)
    (c : Cfg R) : P.real (cfg S Z ⁻¹' {c}) = wt q p c := by
  rw [cfg_preimage, Measure.real,
    h.indepSZ.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _),
    measure_pi_bool_eq h.measS h.iIndepS h.probS h.q_pos.le h.q_lt_one.le,
    measure_pi_bool_eq h.measZ h.iIndepZ h.probZ h.p_pos.le h.p_lt_one.le,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun r _ => bw_nonneg h.q_pos.le h.q_lt_one.le _),
    ENNReal.toReal_ofReal (mul_nonneg
      (Finset.prod_nonneg fun r _ => bw_nonneg h.q_pos.le h.q_lt_one.le _)
      (Finset.prod_nonneg fun r _ => bw_nonneg h.p_pos.le h.p_lt_one.le _)),
    ← Finset.prod_mul_distrib]
  rfl

end Assumption1

/-- The conditional mean `E[f | S = s, Z = z]`: the average of `f` over the event
`{(S, Z) = c}`. -/
noncomputable def condMean (P : Measure Ω) (S Z : Ω → R → Bool) (f : Ω → ℝ) (c : Cfg R) : ℝ :=
  ⨍ ω in cfg S Z ⁻¹' {c}, f ω ∂P

/-- The conditional expected outcome `e_a(s, z) = E[Y_a | S = s, Z = z]` (eq. (1)). -/
noncomputable def eOf (P : Measure Ω) (S Z : Ω → R → Bool) (Y : A → Ω → ℝ) (a : A)
    (c : Cfg R) : ℝ :=
  condMean P S Z (Y a) c

/-- The error `ε_a = Y_a - e_a(S, Z)` (eq. (15)). -/
noncomputable def err (P : Measure Ω) (S Z : Ω → R → Bool) (Y : A → Ω → ℝ) (a : A)
    (ω : Ω) : ℝ :=
  Y a ω - eOf P S Z Y a (cfg S Z ω)

/-- **Assumption A4.** The outcomes are square integrable and, conditional on `(S, Z)`, the
errors of distinct units are uncorrelated:
`E[ε_a ε_{a'} | S, Z] = E[ε_a | S, Z] E[ε_{a'} | S, Z]`. -/
def Assumption4 (P : Measure Ω) (S Z : Ω → R → Bool) (Y : A → Ω → ℝ) : Prop :=
  (∀ a, MemLp (Y a) 2 P) ∧
    ∀ a a', a ≠ a' → ∀ c, condMean P S Z (fun ω => err P S Z Y a ω * err P S Z Y a' ω) c =
      condMean P S Z (err P S Z Y a) c * condMean P S Z (err P S Z Y a') c

/-- **Assumption A4\*.** The errors are jointly independent, and independent of `(S, Z)`. With
`S ⊥ Z` from A1, this is the paper's joint independence of `{ε_a}`, `S` and `Z`. -/
def Assumption4Star (P : Measure Ω) (S Z : Ω → R → Bool) (Y : A → Ω → ℝ) : Prop :=
  iIndepFun (err P S Z Y) P ∧ IndepFun (fun ω a => err P S Z Y a ω) (cfg S Z) P

/-- The EARL estimator as a random variable. -/
noncomputable def earlRV (q p : ℝ) (D : A → Finset R) (S Z : Ω → R → Bool) (Y : A → Ω → ℝ)
    (ω : Ω) : ℝ :=
  earl q p D (cfg S Z ω) fun a => Y a ω

/-- The estimator `τ̂_c` of class (11) as a random variable. -/
noncomputable def estCRV (w : Bool → ℝ) (p : ℝ) (D : A → Finset R) (S Z : Ω → R → Bool)
    (Y : A → Ω → ℝ) (ω : Ω) : ℝ :=
  estC w p D (cfg S Z ω) fun a => Y a ω

/-- **The tower property under A1.** For integrable `f` and any `g`,
`E[g(S, Z) f] = ∑_c P(S, Z = c) g(c) E[f | c]`, the design expectation of `g · E[f | ·]`. -/
theorem integral_comp_mul_eq_E {q p : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {S Z : Ω → R → Bool} (h : Assumption1 q p P S Z) {f : Ω → ℝ} (hf : Integrable f P)
    (g : Cfg R → ℝ) :
    ∫ ω, g (cfg S Z ω) * f ω ∂P = h.design.E fun c => g c * condMean P S Z f c := by
  rw [integral_comp_mul_eq_sum_setAverage h.measurable_cfg hf g, h.design_E]
  simp only [h.measureReal_cfg_preimage, condMean]

omit [DecidableEq R] in
/-- Every configuration has positive probability under A1. -/
lemma wt_pos {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) (c : Cfg R) :
    0 < wt q p c := by
  refine Finset.prod_pos fun r _ => mul_pos ?_ ?_
  · cases (c r).1 <;> simp [bw] <;> linarith
  · cases (c r).2 <;> simp [bw] <;> linarith

end ExperimentLib.Kurennoy
