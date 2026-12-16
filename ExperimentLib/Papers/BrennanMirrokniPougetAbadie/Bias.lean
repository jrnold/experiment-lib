module

public import ExperimentLib.Papers.BrennanMirrokniPougetAbadie.Setting

/-!
# The bias of the difference in means and the folded-graph objective

The results of Brennan, Mirrokni, and Pouget-Abadie (2022) [brennan2022] under the balanced
`K`-cluster design (Definition 3.1, `balancedDesign`): the unit-level bias decomposition
(Lemma F.1), the conditional gaps of the exposure (Lemma F.2), the exact bias under the linear
model and its minimax clustering (Lemma 3.2), the Lipschitz and `Δ`-neighbourhood bounds
(Lemmas 4.1 and 4.2), the trace of `Cov(Z, e)` (Lemma 3.3) and of `Var(d)` (Equation (5)), and the
same statements for any linear exposure `e = CZ` (Appendix A).

## Main definitions

* `Balanced m`: clusterings with every cluster of size `m`.
* `argminOn S f`: the minimizers of `f` over `S`.
* `cutObj Cm clus`: `Σ_i Σ_{j ∉ C(i)} C_ij` for any matrix `C` (`hObj w = cutObj (cmat w)`).
* `linBiasSet`, `lipBiasSet`: the absolute biases over a class of outcome models.

## Main results

* `lemma_F_1`, `lemma_F_2`, `lemma_3_2_bias`, `lemma_3_2_isGreatest`, `lemma_3_2_argmin`,
  `lemma_4_1_bound`, `lemma_4_1_isGreatest`, `lemma_4_1_argmin`, `lemma_4_2_bound`,
  `lemma_3_3_trace`, `lemma_3_3_argmax`, `eq_5_trace`, `eq_5_argmax`.
* `cross_moment_pm`, `lemma_3_3_proof_step_counterexample`: the cross-cluster moment
  `E[Z_i Z_j] = ((K_T − K_C)² − K)/(K(K−1))`, against the printed `(K_T − K_C)²/(K(K−1))`.

## References

* [brennan2022]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.BrennanMirrokniPougetAbadie

/-! ### Arg min over a set -/

/-- The [minimizers of `f` over `S`](goal), for [a set](hyp:S) and [an objective](hyp:f). -/
def argminOn {α : Type*} (S : Set α) (f : α → ℝ) : Set α := {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y}

theorem argminOn_congr {α : Type*} {S : Set α} {f g : α → ℝ} (h : ∀ x ∈ S, f x = g x) :
    argminOn S f = argminOn S g := by
  ext x
  simp only [argminOn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨hx, fun y hyS => by rw [← h x hx, ← h y hyS]; exact hy y hyS⟩
  · rintro ⟨hx, hy⟩; exact ⟨hx, fun y hyS => by rw [h x hx, h y hyS]; exact hy y hyS⟩

/-- A positive affine change of the objective keeps its minimizers. -/
theorem argminOn_affine {α : Type*} (S : Set α) (f : α → ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    argminOn S (fun x => c * f x + d) = argminOn S f := by
  ext x
  simp only [argminOn, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall₂_congr fun y _ => ?_
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

variable {ι σ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ] [DecidableEq κ]

/-- The [clusterings of `ι` into clusters `κ` of size `m` each](goal) (Definition 3.1). -/
def Balanced (m : ℕ) : Set (ι → κ) :=
  {clus | ∀ c, (univ.filter fun i => clus i = c).card = m}

/-- The [cut objective](goal) `Σ_i Σ_{j ∉ C(i)} C_ij` of [a matrix](hyp:Cm) under [a
clustering](hyp:clus). -/
noncomputable def cutObj (Cm : ι → ι → ℝ) (clus : ι → κ) : ℝ :=
  ∑ i, ∑ j, if clus i = clus j then 0 else Cm i j

omit [DecidableEq ι] [Fintype κ] in
theorem hObj_eq_cutObj (w : ι → σ → ℝ) (clus : ι → κ) : hObj w clus = cutObj (cmat w) clus :=
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem cutObj_nonneg [Fintype ι] {Cm : ι → ι → ℝ} (hC : ∀ i j, 0 ≤ Cm i j) (clus : ι → κ) :
    0 ≤ cutObj Cm clus :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hC]

/-! ### Linear exposure models (Lemma 3.2 and Appendix A) -/

section Linear

variable (kT : ℕ) (hn : kT ≤ Fintype.card κ)

/-- The [absolute biases `|τ − E[τ̂_DIM]|`](goal) of the linear exposure models
`Y_i = α_i + β_i Z_i + γ_i (CZ)_i` with [fixed `α`, `β`](hyp:α,β) and [`γ` ranging over the box
`[Γ_0, Γ_1]^N`](hyp:Γ0,Γ1), under [the balanced design](hyp:kT,hn) and [a clustering](hyp:clus). -/
def linBiasSetC (Cm : ι → ι → ℝ) (Γ0 Γ1 : ℝ) (α β : ι → ℝ) (clus : ι → κ) : Set ℝ :=
  {x | ∃ γ : ι → ℝ, (∀ i, γ i ∈ Set.Icc Γ0 Γ1) ∧
    x = |gate (linExpOutcome α β γ Cm)
      - (balancedDesign (C := κ) kT hn).E (dim clus (linExpOutcome α β γ Cm))|}

/-- The same set for [the paper's exposure](hyp:w), Equation (1). -/
def linBiasSet (w : ι → σ → ℝ) (Γ0 Γ1 : ℝ) (α β : ι → ℝ) (clus : ι → κ) : Set ℝ :=
  {x | ∃ γ : ι → ℝ, (∀ i, γ i ∈ Set.Icc Γ0 Γ1) ∧
    x = |gate (linOutcome w α β γ)
      - (balancedDesign (C := κ) kT hn).E (dim clus (linOutcome w α β γ))|}

omit [DecidableEq ι] in
theorem linBiasSet_eq (w : ι → σ → ℝ) (Γ0 Γ1 : ℝ) (α β : ι → ℝ) (clus : ι → κ) :
    linBiasSet kT hn w Γ0 Γ1 α β clus = linBiasSetC kT hn (cmat w) Γ0 Γ1 α β clus := by
  simp only [linBiasSet, linBiasSetC, linOutcome_eq]

omit [DecidableEq ι] [Fintype κ] in
lemma sum_ite_mul_eq (Cm : ι → ι → ℝ) (γ : ι → ℝ) (clus : ι → κ) :
    ∑ i, ∑ j, (if clus i = clus j then 0 else γ i * Cm i j)
      = ∑ i, γ i * ∑ j, (if clus i = clus j then 0 else Cm i j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

omit [DecidableEq ι] in
lemma card_pos_of_balanced {m : ℕ} {clus : ι → κ} (hc : clus ∈ Balanced m) (hm : 0 < m)
    (hK : 0 < Fintype.card κ) : (0 : ℝ) < Fintype.card ι := by
  rw [card_eq_of_card clus m hc]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hK
  positivity

variable (m : ℕ) (h0 : 0 < kT) (h1 : kT < Fintype.card κ)
include h0 h1

/-- **Appendix A, bias.** Under [the balanced design with clusters of size `m > 0` and
`0 < K_T < K`](hyp:hsize,hm,h0,h1), for [the linear exposure model with any matrix
`C`](hyp:α,β,γ,Cm), [`τ − E[τ̂_DIM] = (2/N)(K/(K−1)) Σ_i Σ_{j ∉ C(i)} γ_i C_ij`](goal). -/
theorem bias_linearExposure (Cm : ι → ι → ℝ) (clus : ι → κ) (hsize : clus ∈ Balanced m)
    (hm : 0 < m) (α β γ : ι → ℝ) :
    gate (linExpOutcome α β γ Cm)
        - (balancedDesign (C := κ) kT hn).E (dim clus (linExpOutcome α β γ Cm))
      = 2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * ∑ i, ∑ j, (if clus i = clus j then 0 else γ i * Cm i j) := by
  rw [bias_dim_linearExposure clus kT hn m hsize h0 h1 hm, sum_ite_mul_eq]

/-- **Appendix A, minimax.** For [a nonnegative matrix `C`](hyp:hC) and [a box
`[Γ_0, Γ_1]`](hyp:hΓ), [the largest absolute bias over `γ ∈ [Γ_0, Γ_1]^N` is
`max(|Γ_0|, |Γ_1|) (2/N)(K/(K−1)) Σ_i Σ_{j ∉ C(i)} C_ij`](goal), under [the balanced
design](hyp:hsize,hm,h0,h1). -/
theorem isGreatest_linBiasSetC (Cm : ι → ι → ℝ) (hC : ∀ i j, 0 ≤ Cm i j) (clus : ι → κ)
    (hsize : clus ∈ Balanced m) (hm : 0 < m) {Γ0 Γ1 : ℝ} (hΓ : Γ0 ≤ Γ1) (α β : ι → ℝ) :
    IsGreatest (linBiasSetC kT hn Cm Γ0 Γ1 α β clus)
      (max |Γ0| |Γ1| * (2 / (Fintype.card ι : ℝ)
        * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) * cutObj Cm clus)) := by
  set c : ℝ := 2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
    with hc
  have hN := card_pos_of_balanced hsize hm (by omega)
  have hK : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (show 1 < Fintype.card κ by omega)
  have hc0 : 0 ≤ c := by
    rw [hc]; exact mul_nonneg (div_nonneg (by norm_num) hN.le) (div_nonneg (by linarith)
      (by linarith))
  set h : ι → ℝ := fun i => ∑ j, (if clus i = clus j then 0 else Cm i j) with hh
  have hh0 : ∀ i, 0 ≤ h i := fun i =>
    Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hC]
  have hbias : ∀ γ : ι → ℝ, gate (linExpOutcome α β γ Cm)
      - (balancedDesign (C := κ) kT hn).E (dim clus (linExpOutcome α β γ Cm))
      = c * ∑ i, γ i * h i := fun γ => by
    rw [bias_linearExposure kT hn m h0 h1 Cm clus hsize hm, sum_ite_mul_eq]
  have hcut : cutObj Cm clus = ∑ i, h i := rfl
  have hconst : ∀ a : ℝ, |c * ∑ i, a * h i| = |a| * (c * cutObj Cm clus) := fun a => by
    rw [hcut, ← Finset.mul_sum, show c * (a * ∑ i, h i) = a * (c * ∑ i, h i) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hc0 (Finset.sum_nonneg fun i _ => hh0 i))]
  constructor
  · rcases le_total |Γ0| |Γ1| with hle | hle
    · refine ⟨fun _ => Γ1, fun _ => ⟨hΓ, le_rfl⟩, ?_⟩
      rw [hbias, hconst, max_eq_right hle]
    · refine ⟨fun _ => Γ0, fun _ => ⟨le_rfl, hΓ⟩, ?_⟩
      rw [hbias, hconst, max_eq_left hle]
  · rintro x ⟨γ, hγ, rfl⟩
    rw [hbias, abs_mul, abs_of_nonneg hc0, hcut]
    have hS : |∑ i, γ i * h i| ≤ max |Γ0| |Γ1| * ∑ i, h i := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hh0 i)]
      exact mul_le_mul_of_nonneg_right (abs_le_max_abs_abs (hγ i).1 (hγ i).2) (hh0 i)
    have := mul_le_mul_of_nonneg_left hS hc0
    linarith

/-- **Appendix A, arg min.** Under [the balanced design](hyp:hm,h0,h1), for [a nonnegative
matrix `C`](hyp:hC) and [a nontrivial box](hyp:hΓ,hM), [the balanced clusterings minimizing the
worst-case absolute bias are those minimizing `Σ_i Σ_{j ∉ C(i)} C_ij`](goal). -/
theorem argmin_linBiasSetC (Cm : ι → ι → ℝ) (hC : ∀ i j, 0 ≤ Cm i j) (hm : 0 < m)
    {Γ0 Γ1 : ℝ} (hΓ : Γ0 ≤ Γ1) (hM : 0 < max |Γ0| |Γ1|) (α β : ι → ℝ) :
    argminOn (Balanced m) (fun clus => sSup (linBiasSetC kT hn Cm Γ0 Γ1 α β clus))
      = argminOn (Balanced m) (cutObj Cm) := by
  by_cases hS : ∃ clus : ι → κ, clus ∈ Balanced m
  · obtain ⟨c0, hc0⟩ := hS
    have hN := card_pos_of_balanced hc0 hm (by omega)
    have hK : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (show 1 < Fintype.card κ by omega)
    have hpos : 0 < max |Γ0| |Γ1| * (2 / (Fintype.card ι : ℝ)
        * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))) :=
      mul_pos hM (mul_pos (div_pos (by norm_num) hN) (div_pos (by linarith) (by linarith)))
    rw [argminOn_congr (g := fun clus => max |Γ0| |Γ1| * (2 / (Fintype.card ι : ℝ)
        * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))) * cutObj Cm clus + 0)
      fun clus hclus => by
        rw [(isGreatest_linBiasSetC kT hn m h0 h1 Cm hC clus hclus hm hΓ α β).csSup_eq]
        ring]
    exact argminOn_affine _ _ hpos 0
  · push Not at hS
    ext x
    simp only [argminOn, Set.mem_ofPred_eq]
    exact ⟨fun h => absurd h.1 (hS x), fun h => absurd h.1 (hS x)⟩

/-- **Lemma 3.2, bias.** Under [the balanced design with clusters of size `m > 0` and
`0 < K_T < K`](hyp:hsize,hm,h0,h1), for [the linear model of Equation (1)](hyp:w,α,β,γ),
[`τ − E[τ̂_DIM] = (2/N)(K/(K−1)) Σ_i Σ_{j ∉ C(i)} γ_i Σ_s (w_is/Σ_s w_is)(w_js/Σ_k w_ks)`](goal). -/
theorem lemma_3_2_bias (w : ι → σ → ℝ) (clus : ι → κ) (hsize : clus ∈ Balanced m) (hm : 0 < m)
    (α β γ : ι → ℝ) :
    gate (linOutcome w α β γ)
        - (balancedDesign (C := κ) kT hn).E (dim clus (linOutcome w α β γ))
      = 2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * ∑ i, ∑ j, (if clus i = clus j then 0
            else γ i * ∑ s, w i s / (∑ t, w i t) * (w j s / ∑ k, w k s)) := by
  rw [linOutcome_eq]
  exact bias_linearExposure kT hn m h0 h1 (cmat w) clus hsize hm α β γ

/-- **Lemma 3.2, worst case.** With [nonnegative weights](hyp:hw), under [the balanced
design](hyp:hsize,hm,h0,h1), [the largest absolute bias over `γ ∈ [Γ_0, Γ_1]^N` is
`max(|Γ_0|, |Γ_1|) (2/N)(K/(K−1)) H(C)`](goal). -/
theorem lemma_3_2_isGreatest (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s) (clus : ι → κ)
    (hsize : clus ∈ Balanced m) (hm : 0 < m) {Γ0 Γ1 : ℝ} (hΓ : Γ0 ≤ Γ1) (α β : ι → ℝ) :
    IsGreatest (linBiasSet kT hn w Γ0 Γ1 α β clus)
      (max |Γ0| |Γ1| * (2 / (Fintype.card ι : ℝ)
        * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) * hObj w clus)) := by
  rw [linBiasSet_eq, hObj_eq_cutObj]
  exact isGreatest_linBiasSetC kT hn m h0 h1 (cmat w) (cmat_nonneg w hw) clus hsize hm hΓ α β

/-- **Lemma 3.2, arg min.** With [nonnegative weights](hyp:hw), under [the balanced
design](hyp:hm,h0,h1), for [a nontrivial box `[Γ_0, Γ_1]`](hyp:hΓ,hM), [the balanced
clusterings that minimize the worst-case absolute bias over `γ ∈ [Γ_0, Γ_1]^N` are exactly the
minimizers of `H(C)`](goal). -/
theorem lemma_3_2_argmin (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s) (hm : 0 < m) {Γ0 Γ1 : ℝ}
    (hΓ : Γ0 ≤ Γ1) (hM : 0 < max |Γ0| |Γ1|) (α β : ι → ℝ) :
    argminOn (Balanced m) (fun clus => sSup (linBiasSet kT hn w Γ0 Γ1 α β clus))
      = argminOn (Balanced m) (hObj (κ := κ) w) := by
  simp only [linBiasSet_eq]
  exact argmin_linBiasSetC kT hn m h0 h1 (cmat w) (cmat_nonneg w hw) hm hΓ hM α β

end Linear

/-! ### Outcomes `g_i(Z_i, e_i)` (Lemmas F.1, F.2, 4.1, 4.2) -/

section General

variable (kT : ℕ) (hn : kT ≤ Fintype.card κ)

/-- The [bias `E[τ̂_DIM] − τ*`](goal) of `Y_i = g_i(Z_i, e_i)` under [the balanced
design](hyp:kT,hn) and [a clustering](hyp:clus). -/
noncomputable def biasG (w : ι → σ → ℝ) (clus : ι → κ) (g : ι → ℝ → ℝ → ℝ) : ℝ :=
  (balancedDesign (C := κ) kT hn).E (dim clus (genOutcome w g)) - tauStar g

/-- The [class `Lip_L(e)`](goal): for [each unit and arm `Z = ±1`](hyp:L), `e ↦ g_i(Z, e)` is
`L`-Lipschitz on `[−1, 1]`. -/
def lipClass (L : ℝ) : Set (ι → ℝ → ℝ → ℝ) :=
  {g | ∀ i, ∀ Z ∈ ({1, -1} : Set ℝ), ∀ e ∈ Set.Icc (-1 : ℝ) 1, ∀ e' ∈ Set.Icc (-1 : ℝ) 1,
    |g i Z e - g i Z e'| ≤ L * |e - e'|}

/-- [Equation (4)](goal), the `Δ`-neighbourhood model with [radius `Δ` and bound `B`](hyp:Δ,B):
for each unit and arm `Z = ±1` and `e ∈ [−1, 1]`, `g_i(Z, e) = g_i(Z, Z)` when `|Z − e| < Δ`, and
`|g_i(Z, e) − g_i(Z, Z)| ≤ B` otherwise. -/
def Eq4 (Δ B : ℝ) (g : ι → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ∀ Z ∈ ({1, -1} : Set ℝ), ∀ e ∈ Set.Icc (-1 : ℝ) 1, |Z - e| < Δ → g i Z e = g i Z Z) ∧
    ∀ i, ∀ Z ∈ ({1, -1} : Set ℝ), ∀ e ∈ Set.Icc (-1 : ℝ) 1, Δ ≤ |Z - e| →
      |g i Z e - g i Z Z| ≤ B

/-- The [absolute biases over `Lip_L(e)`](goal) under [the balanced design](hyp:kT,hn), for
[weights](hyp:w) and [a clustering](hyp:clus). -/
def lipBiasSet (w : ι → σ → ℝ) (L : ℝ) (clus : ι → κ) : Set ℝ :=
  {x | ∃ g ∈ lipClass (ι := ι) L, x = |biasG kT hn w clus g|}

variable (m : ℕ) (h0 : 0 < kT) (h1 : kT < Fintype.card κ)
include h0 h1


omit [DecidableEq ι] in
/-- **Lemma F.1.** Under [the balanced design with clusters of size `m` and
`0 < K_T < K`](hyp:hsize,h0,h1), for [any responses `Y_i = g_i(Z_i, e_i)`](hyp:w,g), [`E[τ̂] − τ* =
(1/N) Σ_i E[g_i(Z_i, e_i) − g_i(Z_i, Z_i) | Z_i = 1] − (1/N) Σ_i E[g_i(Z_i, e_i) − g_i(Z_i, Z_i)
| Z_i = −1]`](goal). -/
theorem lemma_F_1 (w : ι → σ → ℝ) (clus : ι → κ) (hsize : clus ∈ Balanced m)
    (g : ι → ℝ → ℝ → ℝ) :
    biasG kT hn w clus g
      = (1 / (Fintype.card ι : ℝ)) * ∑ i,
          condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = true)
            (fun z => g i (pm (z (clus i))) (expo w (fun j => pm (z (clus j))) i)
              - g i (pm (z (clus i))) (pm (z (clus i))))
        - (1 / (Fintype.card ι : ℝ)) * ∑ i,
          condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = false)
            (fun z => g i (pm (z (clus i))) (expo w (fun j => pm (z (clus j))) i)
              - g i (pm (z (clus i))) (pm (z (clus i)))) := by
  have h := E_dim_sub_eq_condE clus kT hn m hsize h0 h1 (genOutcome w g) (fun i => g i 1 1)
    (fun i => g i (-1) (-1))
  unfold biasG tauStar
  rw [h, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · refine condE_congr_on _ _ fun z hz => ?_
    simp only [genOutcome, lift]
    rw [show pm (z (clus i)) = 1 by simp [pm, hz]]
  · refine condE_congr_on _ _ fun z hz => ?_
    simp only [genOutcome, lift]
    rw [show pm (z (clus i)) = -1 by simp [pm, hz]]

omit [DecidableEq ι] in
/-- **Lemma F.2.** With [nonnegative weights and every unit of positive degree](hyp:hw,hdeg),
under [the balanced design with `0 < K_T < K`](hyp:h0,h1), for [any `γ`](hyp:γ), [`(1/N) Σ_i γ_i
(E[Z_i − e_i | Z_i = 1] + E[e_i − Z_i | Z_i = −1]) =
(2/N)(K/(K−1)) Σ_i Σ_{j ∉ C(i)} γ_i C_ij`](goal). -/
theorem lemma_F_2 (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s) (hdeg : ∀ i, 0 < ∑ s, w i s)
    (clus : ι → κ) (γ : ι → ℝ) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, γ i *
        (condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = true)
            (fun z => pm (z (clus i)) - expo w (fun j => pm (z (clus j))) i)
          + condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = false)
            (fun z => expo w (fun j => pm (z (clus j))) i - pm (z (clus i))))
      = 2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * ∑ i, ∑ j, (if clus i = clus j then 0
            else γ i * ∑ s, w i s / (∑ t, w i t) * (w j s / ∑ k, w k s)) := by
  simp only [expo_eq_cmat]
  have hi : ∀ i, γ i *
      (condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = true)
          (fun z => pm (z (clus i)) - ∑ j, cmat w i j * pm (z (clus j)))
        + condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = false)
          (fun z => ∑ j, cmat w i j * pm (z (clus j)) - pm (z (clus i))))
      = 2 * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * ∑ j, (if clus i = clus j then 0 else γ i * cmat w i j) := fun i => by
    rw [condE_gap_rowStochastic clus kT hn h0 h1 (cmat w) i (sum_cmat_eq_one w hw i (hdeg i)),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp only [hi, ← Finset.mul_sum]
  unfold cmat
  ring

omit [DecidableEq ι] in
/-- The common bound behind Lemmas 4.1 and 4.2: if [each unit's response moves by at most
`L` times the exposure gap on each arm](hyp:hT,hC), then [`|E[τ̂] − τ*| ≤
(2/N)(K/(K−1)) L H(C)`](goal), under [the balanced design](hyp:hsize,h0,h1) with [nonnegative
weights and positive degrees](hyp:hw,hdeg). -/
theorem abs_biasG_le (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s) (hdeg : ∀ i, 0 < ∑ s, w i s)
    (clus : ι → κ) (hsize : clus ∈ Balanced m) (g : ι → ℝ → ℝ → ℝ) (L : ℝ)
    (hT : ∀ i, ∀ e ∈ Set.Icc (-1 : ℝ) 1, |g i 1 e - g i 1 1| ≤ L * (1 - e))
    (hC : ∀ i, ∀ e ∈ Set.Icc (-1 : ℝ) 1, |g i (-1) e - g i (-1) (-1)| ≤ L * (e - -1)) :
    |biasG kT hn w clus g|
      ≤ 2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * L * hObj w clus := by
  set D := balancedDesign (C := κ) kT hn
  have hN : (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  have hF2 := lemma_F_2 kT hn h0 h1 w hw hdeg clus (fun _ => L)
  have hbound : ∀ i,
      |condE D (fun z => z (clus i) = true)
          (fun z => g i (pm (z (clus i))) (expo w (fun j => pm (z (clus j))) i)
            - g i (pm (z (clus i))) (pm (z (clus i))))|
        + |condE D (fun z => z (clus i) = false)
          (fun z => g i (pm (z (clus i))) (expo w (fun j => pm (z (clus j))) i)
            - g i (pm (z (clus i))) (pm (z (clus i))))|
      ≤ L * (condE D (fun z => z (clus i) = true)
            (fun z => pm (z (clus i)) - expo w (fun j => pm (z (clus j))) i)
          + condE D (fun z => z (clus i) = false)
            (fun z => expo w (fun j => pm (z (clus j))) i - pm (z (clus i)))) := fun i => by
    have hPT := Pr_treated_pos clus kT hn h0 h1 i
    have hPC := Pr_control_pos clus kT hn h1 i
    rw [mul_add, ← condE_const_mul, ← condE_const_mul]
    refine add_le_add ((abs_condE_le D _ hPT _).trans (condE_mono D _ hPT fun z hz => ?_))
      ((abs_condE_le D _ hPC _).trans (condE_mono D _ hPC fun z hz => ?_))
    · have he := expo_mem_Icc w hw i (hdeg i) (fun j => z (clus j))
      simp only [pm, hz, ite_true] at he ⊢
      exact hT i _ he
    · have he := expo_mem_Icc w hw i (hdeg i) (fun j => z (clus j))
      simp only [pm, hz, Bool.false_eq_true, ite_false] at he ⊢
      exact hC i _ he
  rw [lemma_F_1 kT hn m h0 h1 w clus hsize g, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg hN]
  calc 1 / (Fintype.card ι : ℝ) * |∑ i, (condE D (fun z => z (clus i) = true)
          (fun z => g i (pm (z (clus i))) (expo w (fun j => pm (z (clus j))) i)
            - g i (pm (z (clus i))) (pm (z (clus i))))
        - condE D (fun z => z (clus i) = false)
          (fun z => g i (pm (z (clus i))) (expo w (fun j => pm (z (clus j))) i)
            - g i (pm (z (clus i))) (pm (z (clus i)))))|
      ≤ 1 / (Fintype.card ι : ℝ) * ∑ i, L * (condE D (fun z => z (clus i) = true)
            (fun z => pm (z (clus i)) - expo w (fun j => pm (z (clus j))) i)
          + condE D (fun z => z (clus i) = false)
            (fun z => expo w (fun j => pm (z (clus j))) i - pm (z (clus i)))) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (hbound i))) hN
    _ = _ := by
        rw [hF2, hObj, sum_ite_mul_eq, ← Finset.mul_sum]
        unfold cmat
        ring

omit [DecidableEq ι] in
/-- **Lemma 4.1, bound.** With [nonnegative weights and positive degrees](hyp:hw,hdeg), under
[the balanced design](hyp:hsize,h0,h1), for [`g ∈ Lip_L(e)`](hyp:hg), [`|E[τ̂_DIM] − τ*| ≤
(2/N)(K/(K−1)) L H(C)`](goal). -/
theorem lemma_4_1_bound (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s) (hdeg : ∀ i, 0 < ∑ s, w i s)
    (clus : ι → κ) (hsize : clus ∈ Balanced m) (L : ℝ) (g : ι → ℝ → ℝ → ℝ)
    (hg : g ∈ lipClass L) :
    |biasG kT hn w clus g|
      ≤ 2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * L * hObj w clus := by
  have h1m : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine abs_biasG_le kT hn m h0 h1 w hw hdeg clus hsize g L (fun i e he => ?_) (fun i e he => ?_)
  · have := hg i 1 (by simp) e he 1 h1m
    rwa [abs_of_nonpos (by linarith [he.2] : e - 1 ≤ 0), neg_sub] at this
  · have := hg i (-1) (by simp) e he (-1) hm1
    rwa [abs_of_nonneg (by linarith [he.1] : 0 ≤ e - -1)] at this

omit [DecidableEq ι] in
/-- **Lemma 4.1, tightness.** With [`L ≥ 0`](hyp:hL), [nonnegative weights and positive
degrees](hyp:hw,hdeg), under [the balanced design](hyp:hsize,h0,h1), [the largest absolute bias
over `Lip_L(e)` is `(2/N)(K/(K−1)) L H(C)`](goal), attained by `g_i(Z, e) = L e`. -/
theorem lemma_4_1_isGreatest (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s)
    (hdeg : ∀ i, 0 < ∑ s, w i s) (clus : ι → κ) (hsize : clus ∈ Balanced m) {L : ℝ}
    (hL : 0 ≤ L) :
    IsGreatest (lipBiasSet kT hn w L clus)
      (2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * L * hObj w clus) := by
  refine ⟨⟨fun _ _ e => L * e, fun i Z _ e _ e' _ => by rw [← mul_sub, abs_mul, abs_of_nonneg hL],
    ?_⟩, fun x ⟨g, hg, hx⟩ => hx ▸ lemma_4_1_bound kT hn m h0 h1 w hw hdeg clus hsize L g hg⟩
  have hF1 := lemma_F_1 kT hn m h0 h1 w clus hsize (fun _ _ e => L * e)
  have hF2 := lemma_F_2 kT hn h0 h1 w hw hdeg clus (fun _ => L)
  have hval : biasG kT hn w clus (fun _ _ e => L * e)
      = -(2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * L * hObj w clus) := by
    rw [hF1, ← mul_sub, ← Finset.sum_sub_distrib]
    have hi : ∀ i,
        condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = true)
          (fun z => L * expo w (fun j => pm (z (clus j))) i - L * pm (z (clus i)))
        - condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = false)
          (fun z => L * expo w (fun j => pm (z (clus j))) i - L * pm (z (clus i)))
        = -(L * (condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = true)
              (fun z => pm (z (clus i)) - expo w (fun j => pm (z (clus j))) i)
            + condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = false)
              (fun z => expo w (fun j => pm (z (clus j))) i - pm (z (clus i))))) := fun i => by
      have hA : condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = true)
          (fun z => L * expo w (fun j => pm (z (clus j))) i - L * pm (z (clus i)))
          = (-1) * condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = true)
            (fun z => L * (pm (z (clus i)) - expo w (fun j => pm (z (clus j))) i)) := by
        rw [← condE_const_mul]; exact condE_congr_on _ _ fun z _ => by ring
      have hB : condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = false)
          (fun z => L * expo w (fun j => pm (z (clus j))) i - L * pm (z (clus i)))
          = condE (balancedDesign (C := κ) kT hn) (fun z => z (clus i) = false)
            (fun z => L * (expo w (fun j => pm (z (clus j))) i - pm (z (clus i)))) :=
        condE_congr_on _ _ fun z _ => by ring
      rw [hA, hB, condE_const_mul, condE_const_mul]
      ring
    simp only [hi, Finset.sum_neg_distrib, mul_neg]
    rw [hF2, hObj, sum_ite_mul_eq, ← Finset.mul_sum]
    unfold cmat
    ring
  have hK : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (show 1 < Fintype.card κ by omega)
  have hnn : 0 ≤ 2 / (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
      * L * hObj w clus := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith)
      (by linarith))) hL) ?_
    rw [hObj_eq_cutObj]; exact cutObj_nonneg (cmat_nonneg w hw) clus
  rw [hval, abs_neg, abs_of_nonneg hnn]

omit [DecidableEq ι] in
/-- **Lemma 4.1, arg min.** For [`L > 0`](hyp:hL), [nonnegative weights and positive
degrees](hyp:hw,hdeg), under [the balanced design](hyp:hm,h0,h1), [the balanced clusterings
minimizing the worst-case absolute bias over `Lip_L(e)` are the minimizers of `H(C)`](goal). -/
theorem lemma_4_1_argmin (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s)
    (hdeg : ∀ i, 0 < ∑ s, w i s) (hm : 0 < m) {L : ℝ} (hL : 0 < L) :
    argminOn (Balanced m) (fun clus => sSup (lipBiasSet kT hn w L clus))
      = argminOn (Balanced m) (hObj (κ := κ) w) := by
  by_cases hS : ∃ clus : ι → κ, clus ∈ Balanced m
  · obtain ⟨c0, hc0⟩ := hS
    have hN := card_pos_of_balanced hc0 hm (by omega)
    have hK : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (show 1 < Fintype.card κ by omega)
    have hpos : 0 < 2 / (Fintype.card ι : ℝ)
        * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) * L :=
      mul_pos (mul_pos (div_pos (by norm_num) hN) (div_pos (by linarith) (by linarith))) hL
    rw [argminOn_congr (g := fun clus => 2 / (Fintype.card ι : ℝ)
        * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) * L * hObj w clus + 0)
      fun clus hclus => by
        rw [(lemma_4_1_isGreatest kT hn m h0 h1 w hw hdeg clus hclus hL.le).csSup_eq]
        ring]
    exact argminOn_affine _ _ hpos 0
  · push Not at hS
    ext x
    simp only [argminOn, Set.mem_ofPred_eq]
    exact ⟨fun h => absurd h.1 (hS x), fun h => absurd h.1 (hS x)⟩

omit [DecidableEq ι] in
/-- **Lemma 4.2.** With [nonnegative weights and positive degrees](hyp:hw,hdeg), under [the
balanced design](hyp:hsize,h0,h1), let [`Δ > 0` and `B ≥ 0`](hyp:hΔ,hB) and let [the responses
satisfy Equation (4)](hyp:hg): `g_i(Z, e) = g_i(Z, Z)` when `|Z − e| < Δ` and
`|g_i(Z, e) − g_i(Z, Z)| ≤ B` otherwise. Then
[`|E[τ̂_DIM] − τ*| ≤ (2B/(NΔ))(K/(K−1)) H(C)`](goal). -/
theorem lemma_4_2_bound (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s) (hdeg : ∀ i, 0 < ∑ s, w i s)
    (clus : ι → κ) (hsize : clus ∈ Balanced m) (g : ι → ℝ → ℝ → ℝ) {Δ B : ℝ} (hΔ : 0 < Δ)
    (hB : 0 ≤ B) (hg : Eq4 Δ B g) :
    |biasG kT hn w clus g|
      ≤ 2 * B / ((Fintype.card ι : ℝ) * Δ) * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
        * hObj w clus := by
  obtain ⟨hg0, hgB⟩ := hg
  have key : ∀ i, ∀ Z ∈ ({1, -1} : Set ℝ), ∀ e ∈ Set.Icc (-1 : ℝ) 1,
      |g i Z e - g i Z Z| ≤ B / Δ * |Z - e| := fun i Z hZ e he => by
    by_cases hlt : |Z - e| < Δ
    · rw [hg0 i Z hZ e he hlt, sub_self, abs_zero]; positivity
    · push Not at hlt
      refine (hgB i Z hZ e he hlt).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hΔ]
      exact mul_le_mul_of_nonneg_left hlt hB
  have h := abs_biasG_le kT hn m h0 h1 w hw hdeg clus hsize g (B / Δ)
    (fun i e he => by
      have := key i 1 (by simp) e he
      rwa [abs_of_nonneg (by linarith [he.2] : 0 ≤ 1 - e)] at this)
    (fun i e he => by
      have := key i (-1) (by simp) e he
      rwa [abs_of_nonpos (by linarith [he.1] : -1 - e ≤ 0), neg_sub] at this)
  refine h.trans (le_of_eq ?_)
  field_simp

end General

/-! ### Traces of covariance (Lemma 3.3, Equation (5), Appendix A) -/

section Trace

variable (kT : ℕ) (hn : kT ≤ Fintype.card κ)

/-- The [trace of `Cov_{Z ∼ D(C)}(Z, e)`](goal), `Σ_i Cov(Z_i, e_i)`, for [the paper's
exposure](hyp:w) under [the balanced design](hyp:kT,hn) and [a clustering](hyp:clus). -/
noncomputable def traceCov (w : ι → σ → ℝ) (clus : ι → κ) : ℝ :=
  ∑ i, (balancedDesign (C := κ) kT hn).Cov (fun z => pm (z (clus i)))
    (fun z => expo w (fun j => pm (z (clus j))) i)

/-- The [Equation (5) objective](goal) `Σ_i Σ_{j ∉ C(i)} Σ_s (w_is/Σ_k w_ks)(w_js/Σ_k w_ks)` of
[weights](hyp:w) and [a clustering](hyp:clus). -/
noncomputable def hDose (w : ι → σ → ℝ) (clus : ι → κ) : ℝ :=
  ∑ i, ∑ j, if clus i = clus j then 0
    else ∑ s, w i s / (∑ k, w k s) * (w j s / ∑ k, w k s)

/-- The [trace of `Var_{Z ∼ D(C)}(d)`](goal), `Σ_s Var(d_s)`, for [weights](hyp:w) under [the
balanced design](hyp:kT,hn) and [a clustering](hyp:clus). -/
noncomputable def traceVarDose (w : ι → σ → ℝ) (clus : ι → κ) : ℝ :=
  ∑ s, (balancedDesign (C := κ) kT hn).Var (fun z => dose w (fun j => pm (z (clus j))) s)

variable (h0 : 0 < kT) (h1 : kT < Fintype.card κ)
include h0 h1


omit [DecidableEq ι] in
/-- **Appendix A, trace.** Under [the balanced design with `0 < K_T < K`](hyp:h0,h1), for
[any exposure `e = CZ`](hyp:Cm), [`Tr Cov(Z, e) = (1 − ((K_T − K_C)/K)²) (Σ_ij C_ij −
(K/(K−1)) Σ_i Σ_{j ∉ C(i)} C_ij)`](goal). -/
theorem trace_cov_eq (Cm : ι → ι → ℝ) (clus : ι → κ) :
    ∑ i, (balancedDesign (C := κ) kT hn).Cov (fun z => pm (z (clus i)))
        (fun z => ∑ j, Cm i j * pm (z (clus j)))
      = (1 - (((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) / Fintype.card κ) ^ 2)
        * (∑ i, ∑ j, Cm i j
          - (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1) * cutObj Cm clus) := by
  have hK : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (show 0 < Fintype.card κ by omega)
  have hs : ∀ i, (balancedDesign (C := κ) kT hn).Cov (fun z => pm (z (clus i)))
      (fun z => ∑ j, Cm i j * pm (z (clus j)))
      = ∑ j, Cm i j * (balancedDesign (C := κ) kT hn).Cov (fun z => pm (z (clus i)))
        (fun z => pm (z (clus j))) := fun i => by
    rw [FiniteDesign.Cov_sum_right]
    exact Finset.sum_congr rfl fun j _ => FiniteDesign.Cov_const_mul_right _ _ _ _
  simp only [hs]
  rw [sum_mul_cov_pm clus kT hn h0 h1 Cm, cutObj]
  congr 1
  field_simp
  ring

omit [DecidableEq ι] in
/-- **Lemma 3.3, the identity.** With [nonnegative weights and positive degrees](hyp:hw,hdeg),
under [the balanced design with `0 < K_T < K`](hyp:h0,h1), [`Tr Cov(Z, e) = (1 − ((K_T − K_C)/K)²)
(N − (K/(K−1)) H(C))`](goal). -/
theorem lemma_3_3_trace (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s) (hdeg : ∀ i, 0 < ∑ s, w i s)
    (clus : ι → κ) :
    traceCov kT hn w clus
      = (1 - (((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) / Fintype.card κ) ^ 2)
        * ((Fintype.card ι : ℝ)
          - (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1) * hObj w clus) := by
  unfold traceCov
  simp only [expo_eq_cmat]
  rw [trace_cov_eq kT hn h0 h1 (cmat w) clus, hObj_eq_cutObj]
  simp [sum_cmat_eq_one w hw _ (hdeg _)]

omit [DecidableEq ι] [DecidableEq κ] in
lemma coef_pos :
    0 < 1 - (((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) / Fintype.card κ) ^ 2 := by
  have hp0 := p_pos (C := κ) kT h0 h1
  have hp1 := p_lt_one (C := κ) kT h1
  have hK : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (show 0 < Fintype.card κ by omega)
  have : ((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) / Fintype.card κ
      = 2 * ((kT : ℝ) / Fintype.card κ) - 1 := by field_simp; ring
  rw [this]
  nlinarith

omit [DecidableEq ι] in
/-- **Lemma 3.3.** With [nonnegative weights and positive degrees](hyp:hw,hdeg), under [the
balanced design with `0 < K_T < K`](hyp:h0,h1), [the balanced clusterings maximizing
`Tr Cov(Z, e)` are exactly the minimizers of `H(C)`](goal). -/
theorem lemma_3_3_argmax (w : ι → σ → ℝ) (hw : ∀ i s, 0 ≤ w i s) (hdeg : ∀ i, 0 < ∑ s, w i s)
    (m : ℕ) :
    argminOn (Balanced m) (fun clus : ι → κ => -traceCov kT hn w clus)
      = argminOn (Balanced m) (hObj (κ := κ) w) := by
  have hK : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (show 1 < Fintype.card κ by omega)
  set v := 1 - (((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) / Fintype.card κ) ^ 2
  have hv : 0 < v := coef_pos kT h0 h1
  rw [argminOn_congr (g := fun clus => v * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
      * hObj w clus + -(v * (Fintype.card ι : ℝ))) fun clus _ => by
    rw [lemma_3_3_trace kT hn h0 h1 w hw hdeg clus]; ring]
  exact argminOn_affine _ _ (mul_pos hv (div_pos (by linarith) (by linarith))) _

omit [DecidableEq ι] in
/-- **Equation (5), the identity.** Under [the balanced design with `0 < K_T < K`](hyp:h0,h1),
for [any weights](hyp:w), [`Tr Var(d) = (1 − ((K_T − K_C)/K)²) (Σ_s (Σ_i w_is/Σ_k w_ks)² −
(K/(K−1)) Σ_i Σ_{j ∉ C(i)} Σ_s (w_is/Σ_k w_ks)(w_js/Σ_k w_ks))`](goal). The first term does not
depend on the clustering. -/
theorem eq_5_trace (w : ι → σ → ℝ) (clus : ι → κ) :
    traceVarDose kT hn w clus
      = (1 - (((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) / Fintype.card κ) ^ 2)
        * (∑ s, (∑ i, w i s / ∑ k, w k s) ^ 2
          - (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1) * hDose w clus) := by
  have hK : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (show 0 < Fintype.card κ by omega)
  set Q : ι → ι → ℝ := fun i j => ∑ s, w i s / (∑ k, w k s) * (w j s / ∑ k, w k s) with hQ
  have hdose : ∀ s (z : κ → Bool), dose w (fun j => pm (z (clus j))) s
      = ∑ i, w i s / (∑ k, w k s) * pm (z (clus i)) := fun s z => by
    unfold dose; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvar : traceVarDose kT hn w clus
      = ∑ i, ∑ j, Q i j * (balancedDesign (C := κ) kT hn).Cov (fun z => pm (z (clus i)))
          (fun z => pm (z (clus j))) := by
    unfold traceVarDose
    rw [Finset.sum_congr rfl fun s _ => (balancedDesign (C := κ) kT hn).Var_congr (hdose s)]
    simp only [FiniteDesign.Var_linear_comb, hQ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hsum : ∑ i, ∑ j, Q i j = ∑ s, (∑ i, w i s / ∑ k, w k s) ^ 2 := by
    simp only [hQ]
    calc ∑ i, ∑ j, ∑ s, w i s / (∑ k, w k s) * (w j s / ∑ k, w k s)
        = ∑ i, ∑ s, ∑ j, w i s / (∑ k, w k s) * (w j s / ∑ k, w k s) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ s, ∑ i, ∑ j, w i s / (∑ k, w k s) * (w j s / ∑ k, w k s) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun s _ => by rw [sq, Finset.sum_mul_sum]
  rw [hvar, sum_mul_cov_pm clus kT hn h0 h1 Q, hsum]
  unfold hDose
  congr 1
  field_simp
  ring

omit [DecidableEq ι] in
/-- **Equation (5).** Under [the balanced design with `0 < K_T < K`](hyp:h0,h1), for [any
weights](hyp:w), [the balanced clusterings maximizing `Tr Var(d)` are exactly the minimizers of
`Σ_i Σ_{j ∉ C(i)} Σ_s (w_is/Σ_k w_ks)(w_js/Σ_k w_ks)`](goal). -/
theorem eq_5_argmax (w : ι → σ → ℝ) (m : ℕ) :
    argminOn (Balanced m) (fun clus : ι → κ => -traceVarDose kT hn w clus)
      = argminOn (Balanced m) (hDose (κ := κ) w) := by
  have hK : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (show 1 < Fintype.card κ by omega)
  set v := 1 - (((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) / Fintype.card κ) ^ 2
  have hv : 0 < v := coef_pos kT h0 h1
  rw [argminOn_congr (g := fun clus => v * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
      * hDose w clus + -(v * ∑ s, (∑ i, w i s / ∑ k, w k s) ^ 2)) fun clus _ => by
    rw [eq_5_trace kT hn h0 h1 w clus]; ring]
  exact argminOn_affine _ _ (mul_pos hv (div_pos (by linarith) (by linarith))) _

omit [DecidableEq ι] in
/-- **Appendix A, arg max of the trace.** Under [the balanced design with
`0 < K_T < K`](hyp:h0,h1), for [any exposure matrix `C`](hyp:Cm), [the balanced clusterings
maximizing `Tr Cov(Z, CZ)` are the minimizers of `Σ_i Σ_{j ∉ C(i)} C_ij`](goal). -/
theorem argmax_trace_cov (Cm : ι → ι → ℝ) (m : ℕ) :
    argminOn (Balanced m) (fun clus : ι → κ => -∑ i,
        (balancedDesign (C := κ) kT hn).Cov (fun z => pm (z (clus i)))
          (fun z => ∑ j, Cm i j * pm (z (clus j))))
      = argminOn (Balanced m) (cutObj (κ := κ) Cm) := by
  have hK : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (show 1 < Fintype.card κ by omega)
  set v := 1 - (((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) / Fintype.card κ) ^ 2
  have hv : 0 < v := coef_pos kT h0 h1
  rw [argminOn_congr (g := fun clus => v * ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1))
      * cutObj Cm clus + -(v * ∑ i, ∑ j, Cm i j)) fun clus _ => by
    rw [trace_cov_eq kT hn h0 h1 Cm clus]; ring]
  exact argminOn_affine _ _ (mul_pos hv (div_pos (by linarith) (by linarith))) _

omit [Fintype ι] [DecidableEq ι] in
/-- **The cross-cluster moment (Lemma 3.3's proof, corrected).** Under [the balanced design
with `0 < K_T < K`](hyp:h0,h1), for [units in different clusters](hyp:hij), [`E[Z_i Z_j] =
((K_T − K_C)² − K)/(K(K−1))`](goal). -/
theorem cross_moment_pm (clus : ι → κ) (i j : ι) (hij : clus i ≠ clus j) :
    (balancedDesign (C := κ) kT hn).E (fun z => pm (z (clus i)) * pm (z (clus j)))
      = (((kT : ℝ) - ((Fintype.card κ : ℝ) - kT)) ^ 2 - Fintype.card κ)
        / ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1)) := by
  have hK : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (show 1 < Fintype.card κ by omega)
  have hc := cov_pm clus kT hn h0 h1 i j
  rw [FiniteDesign.Cov_eq, ite_eq_right hij] at hc
  have hE : ∀ k, (balancedDesign (C := κ) kT hn).E (fun z => pm (z (clus k)))
      = 2 * ((kT : ℝ) / Fintype.card κ) - 1 := fun k => by
    rw [FiniteDesign.E_congr _ (pm_eq_unitTreatInd clus k), FiniteDesign.E_sub,
      FiniteDesign.E_const_mul, FiniteDesign.E_const, E_unitTreatInd_balanced clus kT hn k]
  rw [hE, hE] at hc
  have hK1 : (Fintype.card κ : ℝ) - 1 ≠ 0 := by linarith
  have hK0 : (Fintype.card κ : ℝ) ≠ 0 := by linarith
  have hEq : (balancedDesign (C := κ) kT hn).E (fun z => pm (z (clus i)) * pm (z (clus j)))
      = 4 * ((kT : ℝ) / Fintype.card κ) * (1 - (kT : ℝ) / Fintype.card κ)
          * (-1 / ((Fintype.card κ : ℝ) - 1))
        + (2 * ((kT : ℝ) / Fintype.card κ) - 1) * (2 * ((kT : ℝ) / Fintype.card κ) - 1) := by
    linarith [hc]
  rw [hEq]
  field_simp
  ring

end Trace

/-- **Lemma 3.3's printed cross-cluster moment is wrong.** With [`K = 2` clusters and
`K_T = 1`](goal), two units in different clusters always have opposite assignments, so
`E[Z_i Z_j] = −1`, while the printed `(K_T − K_C)²/(K(K−1))` is `0`. -/
theorem lemma_3_3_proof_step_counterexample :
    (balancedDesign (C := Fin 2) 1 (by simp)).E (fun z => pm (z (id (0 : Fin 2)))
        * pm (z (id (1 : Fin 2)))) = -1 ∧
      (((1 : ℝ) - (2 - 1)) ^ 2) / (2 * (2 - 1)) = 0 := by
  refine ⟨?_, by norm_num⟩
  rw [cross_moment_pm (ι := Fin 2) 1 (by simp) (by norm_num) (by simp) id 0 1 (by simp)]
  simp
  norm_num


end ExperimentLib.BrennanMirrokniPougetAbadie
