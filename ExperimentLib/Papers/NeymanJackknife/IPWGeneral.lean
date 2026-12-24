/-
Park & Wager (arXiv:2604.24017v2), §5.2–5.3: the IPW estimator, eqs. (CE_form) and (proxy_form),
and Propositions 15 and 16, for independent entries in arbitrary measurable spaces,
`W ∼ Measure.pi μ`.

* `IPWM μ U`: the IPW structure of §5.2 with measurable exposure indicators (`IPW` in
  `Covariates.lean` is the same structure on a finite product design).
* `IPWM.integral_psi` (`E ψᵢ = τᵢ`), `IPWM.N_nonempty` (`Nᵢ ≠ ∅`).
* `IPWM.CE_form` (eq. (CE_form)), `IPWM.proxyForm` and `IPWM.proxyForm_computable`
  (eq. (proxy_form)), `IPWM.dropProxy_eq_proxyForm_one` (the display after it).
* `IPWM.oracle_bias_prop` (Proposition 15), `IPWM.proxy_error_prop` (Proposition 16).
-/
module

public import ExperimentLib.Papers.NeymanJackknife.BiasGeneral

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace NeymanJackknife

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

omit [Fintype ι] in
/-- [`var(a x + b y) ≤ 2 a² var x + 2 b² var y`](goal). -/
lemma ProjFamily.var_lin_le [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : ProjFamily ι V) (a b : ℝ) (x y : V) :
    F.var (a • x + b • y) ≤ 2 * (a ^ 2 * F.var x) + 2 * (b ^ 2 * F.var y) := by
  have e : a • x + b • y - F.P Finset.univ (a • x + b • y)
      = a • (x - F.P Finset.univ x) + b • (y - F.P Finset.univ y) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]; abel
  unfold var
  rw [e, F.nsq_add]
  have h := F.form_le (a • (x - F.P Finset.univ x)) (b • (y - F.P Finset.univ y))
  rw [F.nsq_smul, F.nsq_smul] at h ⊢
  linarith

/-- [The IPW structure of §5.2](goal) under [a product law](hyp:μ) on arbitrary measurable spaces:
measurable exposure indicators `Tᵢ, Cᵢ ∈ {0, 1}` with `Tᵢ Cᵢ = 0`, `Tᵢ` a function of
`W_{N_{i,1}}` and `Cᵢ` of `W_{N_{i,0}}`, positive propensities `pᵢ = E Tᵢ`, `qᵢ = E Cᵢ`, and
potential outcomes `Yᵢ(1) = Yᵢ(Z = 1ₙ)`, `Yᵢ(0)`. -/
structure IPWM (μ : ∀ i, Measure (X i)) (U : Type*) where
  /-- The treated-exposure indicator `Tᵢ`. -/
  T : U → (∀ i, X i) → ℝ
  /-- The control-exposure indicator `Cᵢ`. -/
  C : U → (∀ i, X i) → ℝ
  /-- `N_{i,1}`: `Tᵢ` reads `W_{N_{i,1}}`. -/
  N1 : U → Finset ι
  /-- `N_{i,0}`: `Cᵢ` reads `W_{N_{i,0}}`. -/
  N0 : U → Finset ι
  /-- The potential outcome `Yᵢ(Z = 1ₙ)`. -/
  Y1 : U → ℝ
  /-- The potential outcome `Yᵢ(Z = 0ₙ)`. -/
  Y0 : U → ℝ
  measT : ∀ i, Measurable (T i)
  measC : ∀ i, Measurable (C i)
  T01 : ∀ i w, T i w = 0 ∨ T i w = 1
  C01 : ∀ i w, C i w = 0 ∨ C i w = 1
  TC : ∀ i w, T i w * C i w = 0
  depT : ∀ i, DependsOn (N1 i) (T i)
  depC : ∀ i, DependsOn (N0 i) (C i)
  p_pos : ∀ i, 0 < ∫ w, T i w ∂Measure.pi μ
  q_pos : ∀ i, 0 < ∫ w, C i w ∂Measure.pi μ

namespace IPWM

variable {μ : ∀ i, Measure (X i)} {U : Type*} (M : IPWM μ U)

/-- [`pᵢ = Pr(Tᵢ = 1)`](goal). -/
noncomputable def p (i : U) : ℝ := ∫ w, M.T i w ∂Measure.pi μ

/-- [`qᵢ = Pr(Cᵢ = 1)`](goal). -/
noncomputable def q (i : U) : ℝ := ∫ w, M.C i w ∂Measure.pi μ

/-- [`Nᵢ = N_{i,1} ∪ N_{i,0}`](goal). -/
def N (i : U) : Finset ι := M.N1 i ∪ M.N0 i

/-- [The IPW unit statistic `ψᵢ = (Tᵢ/pᵢ) Yᵢ(1) − (Cᵢ/qᵢ) Yᵢ(0)`](goal). -/
noncomputable def psi (i : U) (w : ∀ i, X i) : ℝ :=
  M.T i w / M.p i * M.Y1 i - M.C i w / M.q i * M.Y0 i

/-- [`τᵢ = Yᵢ(1) − Yᵢ(0)`](goal). -/
def tau (i : U) : ℝ := M.Y1 i - M.Y0 i

/-- [`ψ̂ᵢₖ = (Tᵢ/pᵢ)(Yᵢ(1) − μ̂ᵢ₁^{(−V_k)}) − (Cᵢ/qᵢ)(Yᵢ(0) − μ̂ᵢ₀^{(−V_k)})`](goal) for
[deterministic imputations](hyp:μ1,μ0). -/
noncomputable def psiHat {κ : Type*} (μ1 μ0 : κ → U → ℝ) (k : κ) (i : U) (w : ∀ i, X i) : ℝ :=
  M.T i w / M.p i * (M.Y1 i - μ1 k i) - M.C i w / M.q i * (M.Y0 i - μ0 k i)

/-- [The proxy of eq. (proxy_form)](goal): `f^{(−A)} = n⁻¹ ∑_{i ∉ H_A} ψᵢ + n⁻¹ ∑_{i ∈ H_A}
((p̃ᵢ/pᵢ) μ̂ᵢ₁ − (q̃ᵢ/qᵢ) μ̂ᵢ₀)`, `p̃ᵢ = E[Tᵢ | W_{−A}]`, for [a set of coordinates](hyp:A) and
[imputations](hyp:m1,m0). -/
noncomputable def proxyForm [Fintype U] [DecidableEq U] (A : Finset ι) (m1 m0 : U → ℝ)
    (w : ∀ i, X i) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i ∈ (halo M.N A)ᶜ, M.psi i w
    + (1 / (Fintype.card U : ℝ)) * ∑ i ∈ halo M.N A,
        (intOutM μ A (M.T i) w / M.p i * m1 i - intOutM μ A (M.C i) w / M.q i * m0 i)

lemma bdT (i : U) : Bd (M.T i) := ⟨M.measT i, 1, fun w => by
  rcases M.T01 i w with h | h <;> simp [h]⟩

lemma bdC (i : U) : Bd (M.C i) := ⟨M.measC i, 1, fun w => by
  rcases M.C01 i w with h | h <;> simp [h]⟩

lemma psi_eq (i : U) : M.psi i = fun w =>
    (M.Y1 i / M.p i) * M.T i w + (-(M.Y0 i / M.q i)) * M.C i w :=
  funext fun w => by unfold psi; ring

lemma psiHat_eq {κ : Type*} (μ1 μ0 : κ → U → ℝ) (k : κ) (i : U) :
    M.psiHat μ1 μ0 k i = fun w => ((M.Y1 i - μ1 k i) / M.p i) * M.T i w
      + (-((M.Y0 i - μ0 k i) / M.q i)) * M.C i w :=
  funext fun w => by unfold psiHat; ring

lemma bd_psi (i : U) : Bd (M.psi i) := by
  rw [psi_eq]; exact ((M.bdT i).const_mul _).add ((M.bdC i).const_mul _)

lemma dependsOn_T (i : U) : DependsOn (M.N i) (M.T i) := (M.depT i).mono Finset.subset_union_left
lemma dependsOn_C (i : U) : DependsOn (M.N i) (M.C i) := (M.depC i).mono Finset.subset_union_right

/-- [`ψᵢ` is a function of `W_{Nᵢ}`](goal). -/
theorem dependsOn_psi (i : U) : DependsOn (M.N i) (M.psi i) := by
  have hT := (dependsOn_iff _ _).mp (M.dependsOn_T i)
  have hC := (dependsOn_iff _ _).mp (M.dependsOn_C i)
  rw [dependsOn_iff]
  intro w w' hw
  simp only [psi, hT w w' hw, hC w w' hw]

/-- [Some assignment has `Tᵢ = 1`](goal), since `pᵢ > 0`. -/
lemma exists_T_eq_one (i : U) : ∃ w, M.T i w = 1 := by
  by_contra h
  push Not at h
  have h0 : M.T i = fun _ => 0 := funext fun w => (M.T01 i w).resolve_right (h w)
  have := M.p_pos i
  rw [h0] at this
  simp at this

/-- [Some assignment has `Cᵢ = 1`](goal), since `qᵢ > 0`. -/
lemma exists_C_eq_one (i : U) : ∃ w, M.C i w = 1 := by
  by_contra h
  push Not at h
  have h0 : M.C i = fun _ => 0 := funext fun w => (M.C01 i w).resolve_right (h w)
  have := M.q_pos i
  rw [h0] at this
  simp at this

/-- [`Nᵢ ≠ ∅`](goal) in the IPW setting: if `N_{i,1} = ∅`, `Tᵢ` is constant, hence `Tᵢ ≡ 1` and
`Cᵢ ≡ 0`, against `qᵢ > 0`. -/
theorem N_nonempty (i : U) : (M.N i).Nonempty := by
  refine Finset.Nonempty.mono Finset.subset_union_left (s := M.N1 i) ?_
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨w0, hw0⟩ := M.exists_T_eq_one i
  obtain ⟨w1, hw1⟩ := M.exists_C_eq_one i
  have hT : M.T i w1 = 1 := by
    rw [← hw0]
    exact (dependsOn_iff _ _).mp (M.depT i) w1 w0 fun j hj => by simp [h] at hj
  have := M.TC i w1
  rw [hT, hw1] at this
  norm_num at this

section Prob

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- [`E(a Tᵢ + b Cᵢ) = a pᵢ + b qᵢ`](goal). -/
lemma integral_lin (i : U) (a b : ℝ) :
    ∫ w, (a * M.T i w + b * M.C i w) ∂Measure.pi μ = a * M.p i + b * M.q i := by
  rw [integral_add (((M.bdT i).const_mul a).integrable _) (((M.bdC i).const_mul b).integrable _),
    integral_const_mul, integral_const_mul]
  rfl

/-- **IPW is unbiased**: [`E ψᵢ = τᵢ`](goal). -/
theorem integral_psi (i : U) : ∫ w, M.psi i w ∂Measure.pi μ = M.tau i := by
  rw [psi_eq, integral_lin, tau]
  have hp : M.p i ≠ 0 := (M.p_pos i).ne'
  have hq : M.q i ≠ 0 := (M.q_pos i).ne'
  field_simp
  ring

/-- [`E[a Tᵢ + b Cᵢ | W_{−A}] = a p̃ᵢ + b q̃ᵢ`](goal). -/
lemma intOutM_lin (A : Finset ι) (i : U) (a b : ℝ) (w : ∀ i, X i) :
    intOutM μ A (fun w => a * M.T i w + b * M.C i w) w
      = a * intOutM μ A (M.T i) w + b * intOutM μ A (M.C i) w := by
  unfold intOutM
  rw [integral_add (((bd_mergeOn (M.bdT i) A w).const_mul a).integrable _)
    (((bd_mergeOn (M.bdC i) A w).const_mul b).integrable _), integral_const_mul,
    integral_const_mul]

variable [Fintype U] [DecidableEq U]

/-! ### Eqs. (CE_form) and (proxy_form) -/

/-- **Eq. (CE_form).** Let [`W` have independent entries in arbitrary measurable spaces](hyp:M).
[`E[τ̂ | W_{−A}] = n⁻¹ ∑_{i ∉ H_A} ψᵢ + n⁻¹ ∑_{i ∈ H_A} ((p̃ᵢ/pᵢ) Yᵢ(1) − (q̃ᵢ/qᵢ) Yᵢ(0))`](goal)
for [any set of coordinates](hyp:A), with `p̃ᵢ = E[Tᵢ | W_{−A}]`, `q̃ᵢ = E[Cᵢ | W_{−A}]`. -/
theorem CE_form (A : Finset ι) (w : ∀ i, X i) :
    intOutM μ A (tauHat M.psi) w
      = (1 / (Fintype.card U : ℝ)) * ∑ i ∈ (halo M.N A)ᶜ, M.psi i w
        + (1 / (Fintype.card U : ℝ)) * ∑ i ∈ halo M.N A,
            (intOutM μ A (M.T i) w / M.p i * M.Y1 i - intOutM μ A (M.C i) w / M.q i * M.Y0 i) := by
  have h : intOutM μ A (tauHat M.psi) w
      = (1 / (Fintype.card U : ℝ)) * ∑ i, intOutM μ A (M.psi i) w := by
    unfold intOutM tauHat
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ => (bd_mergeOn (M.bd_psi i) A w).integrable _]
  rw [h, ← mul_add, ← Finset.sum_compl_add_sum (halo M.N A)]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hdis : Disjoint (M.N i) A := by
      rw [Finset.mem_compl, mem_halo, not_not] at hi; exact hi
    rw [intOutM_of_dependsOn μ (M.dependsOn_psi i) hdis.symm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [psi_eq, intOutM_lin]
    ring

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- [The proxy of eq. (proxy_form) is computable from `W_{−A}`](goal) for [deterministic
imputations](hyp:m1,m0). -/
theorem proxyForm_computable (A : Finset ι) (m1 m0 : U → ℝ) :
    DepOutside A (M.proxyForm A m1 m0) := by
  intro w w' hw
  unfold proxyForm
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hdis : Disjoint (M.N i) A := by
      rw [Finset.mem_compl, mem_halo, not_not] at hi; exact hi
    exact (dependsOn_iff _ _).mp (M.dependsOn_psi i) w w' fun j hj =>
      hw j (Finset.disjoint_left.mp hdis hj)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [depOutside_intOutM μ A (M.T i) w w' hw, depOutside_intOutM μ A (M.C i) w w' hw]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **The drop-and-recompute display after eq. (proxy_form)**, for [any set of
coordinates](hyp:A): [the drop-and-recompute proxy is eq. (proxy_form) with `p̃ᵢ/pᵢ`, `q̃ᵢ/qᵢ`
replaced by `1` and imputations `μ̂₁ = (n − |H_A|)⁻¹ ∑_{j ∉ H_A} (Tⱼ/pⱼ) Yⱼ(1)`, `μ̂₀`
likewise](goal) (eq. (drop_recompute_mu_hat)). -/
theorem dropProxy_eq_proxyForm_one (A : Finset ι) (w : ∀ i, X i) :
    dropProxy M.N M.psi A w
      = (1 / (Fintype.card U : ℝ)) * ∑ i ∈ (halo M.N A)ᶜ, M.psi i w
        + (1 / (Fintype.card U : ℝ)) * ∑ _i ∈ halo M.N A,
            ((1 / ((Fintype.card U : ℝ) - (halo M.N A).card))
                * ∑ j ∈ (halo M.N A)ᶜ, M.T j w / M.p j * M.Y1 j
              - (1 / ((Fintype.card U : ℝ) - (halo M.N A).card))
                * ∑ j ∈ (halo M.N A)ᶜ, M.C j w / M.q j * M.Y0 j) :=
  dropProxy_sub_eq M.N _ _ A w

/-! ### Propositions 15 and 16 -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq U] in
/-- **Proposition 15 (oracle_bias_prop), IPW setting, as printed.** For [the IPW estimator under
independent entries in arbitrary measurable spaces](hyp:M) with [`|ψᵢ| ≤ C`](hyp:hC), [`0 ≤ UB −
Var τ̂ ≤ (C² h_⋆/n²) ∑ᵢ (νᵢ − 1)`](goal). -/
theorem oracle_bias_prop (pt : ι → κ) (C : ℝ) (hC : ∀ i w, |M.psi i w| ≤ C) :
    0 ≤ oracleUBM μ pt (tauHat M.psi) - Var[tauHat M.psi; Measure.pi μ] ∧
      oracleUBM μ pt (tauHat M.psi) - Var[tauHat M.psi; Measure.pi μ]
        ≤ C ^ 2 * hStar M.N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu M.N pt i : ℝ) - 1) :=
  oracle_bias_meas μ M.N pt M.psi (fun i => (M.bd_psi i).1) M.dependsOn_psi M.N_nonempty C hC

/-- [The proxy error `PE = ∑ₖ E(f^{(−V_k)} − E[τ̂ | W_{−V_k}])²`](goal) of the eq. (proxy_form)
proxies with [imputations `μ̂^{(−V_k)}`](hyp:μ1,μ0). -/
noncomputable def proxyErr (pt : ι → κ) (μ1 μ0 : κ → U → ℝ) : ℝ :=
  ∑ k, ∫ w, (M.proxyForm (part pt k) (μ1 k) (μ0 k) w
    - intOutM μ (part pt k) (tauHat M.psi) w) ^ 2 ∂Measure.pi μ

/-- [The heterogeneity term `H_{P,μ̂} = n⁻² ∑ₖ (∑_{i ∈ D_k} (τᵢ − τ̂ᵢ,₋ₖ))²`](goal) with
`τ̂ᵢ,₋ₖ = μ̂ᵢ₁^{(−V_k)} − μ̂ᵢ₀^{(−V_k)}`. -/
noncomputable def hetero (pt : ι → κ) (μ1 μ0 : κ → U → ℝ) : ℝ :=
  1 / (Fintype.card U : ℝ) ^ 2
    * ∑ k, (∑ i ∈ halo M.N (part pt k), (M.tau i - (μ1 k i - μ0 k i))) ^ 2

omit [Fintype U] [DecidableEq U] in
/-- [`Var Tᵢ + Var Cᵢ ≤ 1/2`](goal) for 0/1 indicators. -/
lemma var_T_add_var_C_le (i : U) :
    Var[M.T i; Measure.pi μ] + Var[M.C i; Measure.pi μ] ≤ 1 / 2 := by
  have hT : Var[M.T i; Measure.pi μ] = M.p i - M.p i ^ 2 := by
    rw [variance_eq_sub ((M.bdT i).memLp _ 2)]
    have : M.T i ^ 2 = M.T i := funext fun w => by
      rcases M.T01 i w with h | h <;> simp [h]
    rw [this]; rfl
  have hC : Var[M.C i; Measure.pi μ] = M.q i - M.q i ^ 2 := by
    rw [variance_eq_sub ((M.bdC i).memLp _ 2)]
    have : M.C i ^ 2 = M.C i := funext fun w => by
      rcases M.C01 i w with h | h <;> simp [h]
    rw [this]; rfl
  rw [hT, hC]
  nlinarith [sq_nonneg (M.p i - 1 / 2), sq_nonneg (M.q i - 1 / 2)]

/-- **Proposition 16 (proxy_error_prop).** For [the IPW estimator under independent entries in
arbitrary measurable spaces](hyp:M), proxies of eq. (proxy_form) with [deterministic imputations
`μ̂ᵢ,w^{(−V_k)}`](hyp:μ1,μ0) and [`|ψ̂ᵢₖ| ≤ C'`](hyp:hb), [`0 ≤ PE − H_{P,μ̂} ≤ ((C')² h_⋆/n²) ∑ᵢ
(νᵢ − 1)`](goal). -/
theorem proxy_error_prop (pt : ι → κ) (μ1 μ0 : κ → U → ℝ) (C' : ℝ)
    (hb : ∀ k i w, |M.psiHat μ1 μ0 k i w| ≤ C') :
    0 ≤ M.proxyErr pt μ1 μ0 - M.hetero pt μ1 μ0 ∧
      M.proxyErr pt μ1 μ0 - M.hetero pt μ1 μ0
        ≤ C' ^ 2 * hStar M.N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu M.N pt i : ℝ) - 1) := by
  set n : ℝ := (Fintype.card U : ℝ) with hn
  set h : ℝ := (hStar M.N : ℝ)
  set F := projFam μ
  set tx : U → BdFun X := fun i => ⟨M.T i, M.bdT i⟩
  set cx : U → BdFun X := fun i => ⟨M.C i, M.bdC i⟩
  set a : κ → U → ℝ := fun k i => (M.Y1 i - μ1 k i) / M.p i
  set b : κ → U → ℝ := fun k i => -((M.Y0 i - μ0 k i) / M.q i)
  -- `g_{i,k} = E[ψ̂ᵢₖ | W_{−V_k}]`
  set G : κ → U → BdFun X := fun k i =>
    a k i • F.P (part pt k) (tx i) + b k i • F.P (part pt k) (cx i)
  have hGv : ∀ k i w, (G k i).1 w = a k i * intOutM μ (part pt k) (M.T i) w
      + b k i * intOutM μ (part pt k) (M.C i) w := fun k i w => rfl
  set Dk : κ → Finset U := fun k => halo M.N (part pt k)
  set S : κ → BdFun X := fun k => ∑ i ∈ Dk k, G k i
  have hSv : ∀ k, (S k).1 = fun w => ∑ i ∈ Dk k, (G k i).1 w := fun k => by
    funext w; simp only [S]; rw [Submodule.coe_sum, Finset.sum_apply]
  have hTl : ∀ i, F.IsLocal (M.N i) (tx i) := fun i => isLocal_of_dependsOn μ (M.dependsOn_T i)
  have hCl : ∀ i, F.IsLocal (M.N i) (cx i) := fun i => isLocal_of_dependsOn μ (M.dependsOn_C i)
  have hGl : ∀ k i, F.IsLocal (M.N i) (G k i) := fun k i A hA => by
    simp only [G]
    rw [map_add, map_smul, map_smul, (hTl i).P F (part pt k) A hA, (hCl i).P F (part pt k) A hA]
  -- step 1: the proxy minus the conditional expectation
  have hstep1 : ∀ k w, M.proxyForm (part pt k) (μ1 k) (μ0 k) w
      - intOutM μ (part pt k) (tauHat M.psi) w = -(1 / n) * (S k).1 w := by
    intro k w
    have key : ∑ i ∈ halo M.N (part pt k), (intOutM μ (part pt k) (M.T i) w / M.p i * μ1 k i
          - intOutM μ (part pt k) (M.C i) w / M.q i * μ0 k i)
        - ∑ i ∈ halo M.N (part pt k), (intOutM μ (part pt k) (M.T i) w / M.p i * M.Y1 i
          - intOutM μ (part pt k) (M.C i) w / M.q i * M.Y0 i)
        = -(S k).1 w := by
      rw [hSv]
      simp only [hGv, a, b, Dk]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [M.CE_form]
    unfold proxyForm
    rw [← hn]
    linear_combination (1 / n) * key
  -- step 2: `PE = H + n⁻² ∑ₖ Var(∑_{i ∈ D_k} g_{i,k})`
  have hES : ∀ k, ∫ w, (S k).1 w ∂Measure.pi μ = ∑ i ∈ Dk k, (M.tau i - (μ1 k i - μ0 k i)) := by
    intro k
    rw [hSv, integral_finsetSum _ fun i _ => (Bd.integrable (G k i).2 _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hGv]
    rw [integral_add ((((M.bdT i).intOutM μ _).const_mul _).integrable _)
      ((((M.bdC i).intOutM μ _).const_mul _).integrable _), integral_const_mul, integral_const_mul]
    have e1 : ∫ w, intOutM μ (part pt k) (M.T i) w ∂Measure.pi μ = M.p i :=
      integral_merge μ (M.bdT i) _
    have e2 : ∫ w, intOutM μ (part pt k) (M.C i) w ∂Measure.pi μ = M.q i :=
      integral_merge μ (M.bdC i) _
    rw [e1, e2, tau]
    have hp : M.p i ≠ 0 := (M.p_pos i).ne'
    have hq : M.q i ≠ 0 := (M.q_pos i).ne'
    simp only [a, b]
    field_simp
    ring
  have hPE : M.proxyErr pt μ1 μ0 = M.hetero pt μ1 μ0 + 1 / n ^ 2 * ∑ k, F.var (S k) := by
    unfold proxyErr hetero
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ w, (M.proxyForm (part pt k) (μ1 k) (μ0 k) w
        - intOutM μ (part pt k) (tauHat M.psi) w) ^ 2 = (1 / n) ^ 2 * (S k).1 w ^ 2 := fun w => by
      rw [hstep1]; ring
    simp only [e]
    have hv : ∫ w, (S k).1 w ^ 2 ∂Measure.pi μ
        = F.var (S k) + (∫ w, (S k).1 w ∂Measure.pi μ) ^ 2 := by
      rw [projFam_var, variance_eq_sub (Bd.memLp (S k).2 _ 2)]
      simp only [Pi.pow_apply]
      ring
    rw [integral_const_mul, hv, hES]
    ring
  rw [hPE, add_sub_cancel_left]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => F.nsq_nonneg _), ?_⟩
  -- step 3: at most `h_⋆` units share a Hoeffding component
  have hstep3 : ∀ k, F.var (S k) ≤ h * ∑ i ∈ Dk k, F.var (G k i) := fun k =>
    F.var_sum_le M.N (G k) (hGl k) (Dk k)
  -- step 4: `Var g_{i,k} ≤ 2 C'² (Var p̃ + Var q̃)`
  set pt' : κ → U → ℝ := fun k i => F.var (F.P (part pt k) (tx i))
  set qt' : κ → U → ℝ := fun k i => F.var (F.P (part pt k) (cx i))
  have hv0 : ∀ x : BdFun X, 0 ≤ F.var x := fun x => F.nsq_nonneg _
  have hstep4 : ∀ k i, F.var (G k i) ≤ 2 * C' ^ 2 * (pt' k i + qt' k i) := by
    intro k i
    have ha : |a k i| ≤ C' := by
      obtain ⟨w, hw⟩ := M.exists_T_eq_one i
      have hc : M.C i w = 0 := by have := M.TC i w; rwa [hw, one_mul] at this
      have := hb k i w
      simp only [psiHat_eq, hw, hc, mul_one, mul_zero, add_zero] at this
      exact this
    have hb' : |b k i| ≤ C' := by
      obtain ⟨w, hw⟩ := M.exists_C_eq_one i
      have ht : M.T i w = 0 := by have := M.TC i w; rwa [hw, mul_one] at this
      have := hb k i w
      simp only [psiHat_eq, hw, ht, mul_one, mul_zero, zero_add] at this
      exact this
    have ha2 : a k i ^ 2 ≤ C' ^ 2 := by nlinarith [sq_abs (a k i), abs_nonneg (a k i)]
    have hb2 : b k i ^ 2 ≤ C' ^ 2 := by nlinarith [sq_abs (b k i), abs_nonneg (b k i)]
    refine (F.var_lin_le (a k i) (b k i) _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_right ha2 (hv0 (F.P (part pt k) (tx i)))
    have h2 := mul_le_mul_of_nonneg_right hb2 (hv0 (F.P (part pt k) (cx i)))
    simp only [pt', qt']
    linarith
  -- step 5: regroup by unit, `∑_{k : i ∈ D_k} Var p̃ ≤ (νᵢ − 1) Var Tᵢ`
  have hswap : ∑ k, ∑ i ∈ Dk k, (pt' k i + qt' k i)
      = ∑ i, ∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (M.N i) (part pt k)),
          (pt' k i + qt' k i) := by
    simp only [Dk, halo, Finset.sum_filter]
    exact Finset.sum_comm
  have hstep5 : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (M.N i) (part pt k)),
      (pt' k i + qt' k i) ≤ ((nu M.N pt i : ℝ) - 1) * (1 / 2) := by
    intro i
    rw [Finset.sum_add_distrib]
    have h1 := F.sum_var_P_le M.N pt i (tx i) (hTl i)
    have h2 := F.sum_var_P_le M.N pt i (cx i) (hCl i)
    have hnu : (1 : ℝ) ≤ nu M.N pt i := by exact_mod_cast one_le_nu_cov M.N pt (M.N_nonempty i)
    have hTC := M.var_T_add_var_C_le i
    rw [projFam_var] at h1 h2
    simp only [pt', qt']
    have h3 := mul_le_mul_of_nonneg_left hTC (sub_nonneg.mpr hnu)
    rw [mul_add] at h3
    exact (add_le_add h1 h2).trans h3
  have hh : 0 ≤ h := Nat.cast_nonneg _
  calc 1 / n ^ 2 * ∑ k, F.var (S k)
      ≤ 1 / n ^ 2 * ∑ k, h * ∑ i ∈ Dk k, 2 * C' ^ 2 * (pt' k i + qt' k i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (hstep3 k).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep4 k i) hh))
          (by positivity)
    _ = 1 / n ^ 2 * (h * (2 * C' ^ 2)) * ∑ i,
          ∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (M.N i) (part pt k)),
            (pt' k i + qt' k i) := by
        rw [← hswap]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1 / n ^ 2 * (h * (2 * C' ^ 2)) * ∑ i, ((nu M.N pt i : ℝ) - 1) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep5 i) (by positivity)
    _ = C' ^ 2 * h / n ^ 2 * ∑ i, ((nu M.N pt i : ℝ) - 1) := by
        rw [← Finset.sum_mul]; ring

end Prob

end IPWM

end NeymanJackknife
end ExperimentLib
