/-
Jia, Kallus & Yu (arXiv:2312.15574v6): counterexamples to Lemmas 6 and 7 and to
the second part of Proposition 1, what fails without independence across units, and two caveats.

The counterexample to Lemma 7 and the shared-start examples are models with random states
(`Markov.fullModel`, `Markov.latentModel` in `FullModel.lean`): finite states, outcome functions in
`[0, 1]`, no noise (`σ = 0`), per-unit Markov transitions that depend on the unit's own treatment,
rapid mixing at the stated rate, and the fair Bernoulli clustered switchback design. The Lemma 6
instance has one state, so its outcome `Y_t = W_t` is the same random variable in the mean model
and the full model. The Proposition 1 instance is about the GATE, which depends only on conditional
means (`Markov.full_m`).

* `Ex73.cov_exceeds_mixing_bound` (Lemma 6, "covariance of outcomes"): one unit, one state,
  `T = ℓ = 2`, `Y_t = W_t`. Rapid mixing holds for every `t_mix`; with `e^{−1/t_mix} = 1/8`,
  `Cov(Y_0, Y_1) = 1/4 > 1/8`. The lemma conditions on `W ∈ A`, but the design still moves both
  outcomes through the shared block. `Ex73.var_exceeds_diagonal_bound`: the bound also fails at
  `t = t'` for a single assignment, since noise `±2` gives variance 4 against 1. It holds for a
  single assignment and distinct unit-rounds (`Realization.abs_cc_le`).
* `Ex74.cov_hD_exceeds_block_bound` (Lemma 7, "far-apart HT terms"): one unit, the copy chain with
  `ρ = 1/2` started in state 0, random states, `T = 9`, `ℓ = 7`, `r = 0`, `t = 0`, `t' = 8` (so
  `t + ℓ < t' − r` and the blocks differ): `Cov(Δ̂_0, Δ̂_8) = 129/2048 > 8ρ⁸ = 64/2048`. Of this,
  `127/2048` is the conditional-mean part (`Ex74.meanModel_cov_hD_eq`) and `2/2048` the
  conditional-covariance part. The repaired bound `4ρ^{t'−t} + 8ρ^{t'−t−ℓ}` is
  `Model.abs_cov_hD_le_far`.
* `ExShared` (why Lemma 1, Proposition 3 and Theorem 1 need the independence across units that the
  paper assumes): `N` units, singleton clusters, no interference, `T = ℓ = 1`, copy chains with
  `ρ = 1/2` that all start in one shared state `θ ~ Ber(1/2)`. Outcomes of distinct units are then
  dependent given `W`, which the paper excludes, so these are not counterexamples to the paper's
  statements.
  `cov_hD_ne`: units `i ≠ i'` are not adjacent in the dependence graph, yet
  `Cov(Δ̂_i, Δ̂_{i'}) = 1/16`. `var_est`, `mse_est`: `Var Δ̂^r = MSE = 1/16 + (14/16)/N` for every
  `r`. `var_bound_lt_var_est`: with `r = 2 ≥ t_mix = 1/ln 2`, this exceeds Proposition 3's bound
  `48/N` once `N ≥ 755`. `mse_bound_lt_mse_est`: with `r = 5`, it exceeds Theorem 1's bound
  `4ρ^{10} + 96/N` once `N ≥ 1624`. `Ex28.shared_state_dep_counterexample` is the case `N = 2`.
* `ExPmin.pmin_ne` (caveat, eq. `eq:p_min`): with `T = ℓ = r = 1` and one unit, `p_min = 1/2`,
  not `2^{−d(1 + ⌈r/ℓ⌉)} = 1/4`, because the window is truncated at round 0. Equality holds
  for `T ≥ r + ℓ` (`Setup.pmin_eq`) and `≥` always (`Setup.pmin_ge`), which is the
  direction the variance bound needs.
* `card_dep_bound_counterexample` (caveat, Corollary 4): without interference (`nb i = {i}`, so
  `D = 0`), the printed count `|{i' : i ≁ i'}| ≤ D d_Π(i) N_c` is `0`, but every unit depends on
  itself. The factor should be `D + 1` (`Setup.card_dep_le`).
* `Ex22.abs_sub_gate_eq` (Proposition 1, second part, false): for every `N`, with `T = 1` and copy
  chains started all in state 0 or all in state 1, `|Δ_𝒟 − Δ_𝒟'| = ρ`, not
  `O(t_mix log(NT)/(NT))`.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.FullModel
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign)

set_option linter.unusedSectionVars false

namespace JiaKallusYu

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

/-! ### Computation helpers -/

namespace Setup

variable (S : Setup U K)

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma readsOnly_cell (c : K × Fin S.T) (φ : Bool → ℝ) :
    Statistics.DesignBased.ReadsOnly (α := fun _ => Bool) {c} (fun A => φ (A c)) := by
  intro A A' h; show φ (A c) = φ (A' c); rw [h c (Finset.mem_singleton_self c)]

omit [Fintype U] [DecidableEq U] in
lemma E_cell (c : K × Fin S.T) (φ : Bool → ℝ) :
    S.design.E (fun A => φ (A c)) = S.q * φ true + (1 - S.q) * φ false := by
  rw [S.design_eq, FiniteDesign.E_prod_apply, coinDesign_E]

omit [Fintype U] [DecidableEq U] in
/-- [The expectation of a function of two distinct cells](goal). -/
lemma E_pair {c c' : K × Fin S.T} (hc : c ≠ c') (φ : Bool → Bool → ℝ) :
    S.design.E (fun A => φ (A c) (A c'))
      = S.q * S.q * φ true true + S.q * (1 - S.q) * φ true false
        + (1 - S.q) * S.q * φ false true + (1 - S.q) * (1 - S.q) * φ false false := by
  have hd : Disjoint ({c} : Finset (K × Fin S.T)) {c'} := Finset.disjoint_singleton.mpr hc
  have hprod : ∀ (f g : Bool → ℝ), S.design.E (fun A => f (A c) * g (A c'))
      = (S.q * f true + (1 - S.q) * f false) * (S.q * g true + (1 - S.q) * g false) := by
    intro f g
    rw [S.E_mul_disj hd (S.readsOnly_cell c f) (S.readsOnly_cell c' g), E_cell, E_cell]
  let ix : Bool → ℝ := fun x => if x then 1 else 0
  let nx : Bool → ℝ := fun x => if x then 0 else 1
  have hpt : (fun A : K × Fin S.T → Bool => φ (A c) (A c'))
      = fun A => φ true true * (ix (A c) * ix (A c')) + φ true false * (ix (A c) * nx (A c'))
        + φ false true * (nx (A c) * ix (A c')) + φ false false * (nx (A c) * nx (A c')) := by
    funext A
    cases A c <;> cases A c' <;> simp [ix, nx]
  rw [hpt, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add,
    FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, hprod, hprod, hprod, hprod]
  simp [ix, nx]
  ring

omit [Fintype U] [DecidableEq U] [Fintype K] in
/-- With [singleton neighbourhoods](hyp:hnb), [`cells(0, i, t) = {(clus i, blk t)}`](goal). -/
lemma cells_zero_single {i : U} (hnb : S.nb i = {i}) (t : Fin S.T) :
    S.cells 0 i t = {(S.clus i, S.blk t)} := by
  have hw : S.window 0 t = {t} := by
    ext s; rw [mem_window, Finset.mem_singleton]
    constructor
    · intro h; exact Fin.ext (by omega)
    · rintro rfl; omega
  simp [cells, hnb, hw]

lemma X_zero_single {i : U} (hnb : S.nb i = {i}) (a : Bool) (t : Fin S.T)
    (A : K × Fin S.T → Bool) :
    S.X 0 a i t (S.treat A) = if A (S.clus i, S.blk t) = a then 1 else 0 := by
  unfold X
  rw [if_congr (S.exposed_treat_iff 0 a i t A) rfl rfl, cells_zero_single S hnb]
  simp

lemma expProb_zero_single {i : U} (hnb : S.nb i = {i}) (a : Bool) (t : Fin S.T) :
    S.expProb 0 a i t = S.prob a := by
  rw [expProb_eq, cells_zero_single S hnb]; simp

/-- With [singleton neighbourhoods](hyp:hnb) and [the fair design](hyp:hq), [`gHT = ±2` by the
cell's arm](goal). -/
lemma gHT_zero_single {i : U} (hnb : S.nb i = {i}) (hq : S.q = 1 / 2) (t : Fin S.T)
    (A : K × Fin S.T → Bool) :
    S.gHT 0 i t A = if A (S.clus i, S.blk t) then 2 else -2 := by
  unfold gHT
  rw [X_zero_single S hnb, X_zero_single S hnb, expProb_zero_single S hnb,
    expProb_zero_single S hnb]
  unfold prob
  rw [hq]
  cases A (S.clus i, S.blk t) <;> norm_num

end Setup

namespace Model

variable {S : Setup U K}

/-- For [a deterministic model](hyp:μbar), [`Cov(Δ̂_a, Δ̂_b) = Cov(g_a m_a, g_b m_b)`](goal). -/
lemma ofMean_cov_hD (μbar : U → Fin S.T → (U → Fin S.T → Bool) → ℝ) (r : ℕ) (i : U)
    (t : Fin S.T) (i' : U) (t' : Fin S.T) :
    (ofMean S μbar).joint.Cov ((ofMean S μbar).hD r i t) ((ofMean S μbar).hD r i' t')
      = S.design.Cov (fun A => S.gHT r i t A * μbar i t (S.treat A))
          (fun A => S.gHT r i' t' A * μbar i' t' (S.treat A)) := by
  rw [cov_hD]
  simp only [ofMean_cc, mul_zero, FiniteDesign.E_const, zero_add, ofMean_m]

omit [Fintype U] [DecidableEq U] in
/-- For [any model](hyp:M), [covariances of functions of the assignment are design
covariances](goal). -/
lemma joint_cov_fst {Ω : Type*} [Fintype Ω] (M : Model S Ω) (F G : (K × Fin S.T → Bool) → ℝ) :
    M.joint.Cov (fun z => F z.1) (fun z => G z.1) = S.design.Cov F G := by
  unfold joint
  rw [cov_mixDesign]
  simp only [FiniteDesign.Cov_eq, FiniteDesign.E_const, sub_self, zero_add]

end Model

/-- **Closed form for the copy chain from state 0.** If [`D_i(1) = 0`](hyp:hD0) then
[`P(S_n = 1 | W = w) = (1 − ρ) Σ_{k ≤ n} ρ^{n−k} w_k`](goal). -/
lemma CopyChain.law_closed (S : Setup U K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (D : U → Bool → ℝ) (hD : ∀ i, IsProb (D i)) (i : U) (hD0 : D i true = 0)
    (w : U → Fin S.T → Bool) :
    ∀ n, (copyChain S ρ hρ0 hρ1 D hD).law D i w n true
      = (1 - ρ) * ∑ k ∈ range (n + 1), ρ ^ (n - k) * (if Markov.col w k i then 1 else 0)
  | 0 => by
      rw [CopyChain.law_zero_true, hD0]
      simp only [mul_zero, zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul]
  | n + 1 => by
      rw [CopyChain.law_succ_true, CopyChain.law_closed S hρ0 hρ1 D hD i hD0 w n,
        Finset.sum_range_succ _ (n + 1), Nat.sub_self, pow_zero, one_mul, mul_add, ← mul_assoc,
        mul_comm ρ (1 - ρ), mul_assoc, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← mul_assoc, ← pow_succ', show n + 1 - k = n - k + 1 by omega]

/-! ### Lemma 6 is false -/

namespace Ex73

/-- One unit, one cluster, `T = ℓ = 2`. -/
noncomputable abbrev S : Setup Unit Unit where
  T := 2
  ℓ := 2
  hℓ := by norm_num
  clus := fun _ => ()
  nb := fun _ => {()}
  self_mem := by simp
  q := 1 / 2
  hq0 := by norm_num
  hq1 := by norm_num

/-- The [one-state chain with `Y_t = W_t`](goal). -/
noncomputable def Mk : Markov S Unit where
  init := fun _ _ => 1
  init_isProb := fun _ => ⟨fun _ => zero_le_one, by simp⟩
  P := fun _ _ _ _ _ => 1
  P_nonneg := fun _ _ _ _ _ => zero_le_one
  P_sum := fun _ _ _ _ => by simp
  P_local := fun _ _ _ _ _ => rfl
  μ := fun i _ _ v => if v i then 1 else 0
  μ_mem := fun i t s v => by constructor <;> split_ifs <;> norm_num
  μ_local := fun i t s v v' h => by rw [h i (S.self_mem i)]

/-- [The one-state chain mixes at every rate `ρ ≥ 0`](goal). -/
lemma contraction {ρ : ℝ} (hρ : 0 ≤ ρ) : Mk.Contraction ρ := by
  intro i n v f g hf hg
  have : tv (push f (Mk.P i n v)) (push g (Mk.P i n v)) = 0 := by
    unfold tv push
    have h1 := hf.2; have h2 := hg.2
    simp only [Fintype.univ_unit, Finset.sum_singleton] at h1 h2 ⊢
    simp [Mk, h1, h2]
  rw [this]; exact mul_nonneg hρ (tv_nonneg _ _)

lemma mean_eq (t : Fin S.T) (w : Unit → Fin S.T → Bool) :
    Mk.mean Mk.init () t w = if w () t then 1 else 0 := by
  have hp := (Mk.law_isProb Mk.init_isProb () w t.val).2
  simp only [Fintype.univ_unit, Finset.sum_singleton] at hp
  unfold Markov.mean
  simp only [Fintype.univ_unit, Finset.sum_singleton, hp, one_mul]
  simp only [Mk, Markov.col, dif_pos t.isLt]

/-- **Lemma 6 is false.** [Rapid mixing holds with `e^{−1/t_mix} = 1/8`, yet
`|Cov(Y_0, Y_1)| = 1/4 > (1/8)^{|0 − 1|}`](goal). -/
theorem cov_exceeds_mixing_bound :
    Mk.Contraction (1 / 8) ∧
      Mk.meanModel.joint.Cov (fun z => Mk.meanModel.Y () 0 (S.treat z.1) z.2)
        (fun z => Mk.meanModel.Y () 1 (S.treat z.1) z.2) = 1 / 4 ∧
      (1 / 8 : ℝ) ^ 1 < 1 / 4 := by
  refine ⟨contraction (by norm_num), ?_, by norm_num⟩
  have hY : ∀ (t : Fin S.T) (z : (Unit × Fin S.T → Bool) × Unit),
      Mk.meanModel.Y () t (S.treat z.1) z.2 = (fun A => if A ((), 0) then (1 : ℝ) else 0) z.1 := by
    intro t z
    show Mk.mean Mk.init () t (S.treat z.1) = _
    rw [mean_eq]
    have hb : S.blk t = ⟨0, by decide⟩ := by
      apply Fin.ext; show t.val / 2 = 0; have : t.val < 2 := t.isLt; omega
    simp [Setup.treat, hb]
  rw [FiniteDesign.Cov_congr _ (hY 0) (hY 1)]
  refine (Model.joint_cov_fst Mk.meanModel (fun A => if A ((), 0) then (1 : ℝ) else 0)
    (fun A => if A ((), 0) then (1 : ℝ) else 0)).trans ?_
  rw [FiniteDesign.Cov_eq]
  have h1 := S.E_cell ((), 0) (fun b => (if b then (1 : ℝ) else 0) * (if b then 1 else 0))
  have h2 := S.E_cell ((), 0) (fun b => if b then (1 : ℝ) else 0)
  simp only at h1 h2
  rw [h1, h2]
  simp [S]; norm_num

/-- The [noise `±2` with probability 1/2 each](goal), so `σ² = 4`. -/
def noise2 : Unit × Fin S.T → Bool → ℝ := fun _ b => if b then 2 else -2

/-- **Lemma 6 also fails on the diagonal, for a single assignment.** [The chain mixes at rate
`1/8`, the noise `±2` has mean zero, and `Var(Y_t | W = w) = 4` for every round and every
assignment](goal), while the lemma's bound at `t = t'` is `(1/8)⁰ = 1`. -/
theorem var_exceeds_diagonal_bound :
    Mk.Contraction (1 / 8) ∧ (∀ a, (uniformDesign Bool).E (noise2 a) = 0) ∧
      ∀ (t : Fin S.T) (w : Unit → Fin S.T → Bool),
        (Mk.fullModel (fun _ => uniformDesign Bool) noise2).cc () t () t w = 4 := by
  have h0 : ∀ a, (uniformDesign Bool).E (noise2 a) = 0 := fun a => by
    rw [E_uniformDesign]; simp [noise2]
  refine ⟨contraction (by norm_num), h0, fun t w => ?_⟩
  unfold Model.cc Markov.fullModel
  simp only
  rw [cov_mixDesign]
  have h1 : ∀ θ : Unit → Path Unit S.T, (prodDesign (α := fun _ : Unit × Fin S.T => Bool)
        (fun _ => uniformDesign Bool)).Cov
      (fun ω => Mk.μ () t (Path.get (θ ()) (t.val + 1)) (Markov.col w t.val)
        + noise2 ((), t) (ω ((), t)))
      (fun ω => Mk.μ () t (Path.get (θ ()) (t.val + 1)) (Markov.col w t.val)
        + noise2 ((), t) (ω ((), t))) = 4 := by
    intro θ
    rw [cov_const_add]
    have hcp := cov_prod_apply (fun _ : Unit × Fin S.T => uniformDesign Bool) ((), t)
      (noise2 ((), t)) (noise2 ((), t))
    beta_reduce at hcp
    rw [hcp, FiniteDesign.Cov_eq, h0, E_uniformDesign]
    simp [noise2]; norm_num
  have h2 : ∀ θ : Unit → Path Unit S.T, (prodDesign (α := fun _ : Unit × Fin S.T => Bool)
        (fun _ => uniformDesign Bool)).E
      (fun ω => Mk.μ () t (Path.get (θ ()) (t.val + 1)) (Markov.col w t.val)
        + noise2 ((), t) (ω ((), t))) = if Markov.col w t.val () then 1 else 0 := by
    intro θ
    rw [E_const_add, FiniteDesign.E_prod_apply (α := fun _ : Unit × Fin S.T => Bool)
      (fun _ => uniformDesign Bool) ((), t) (noise2 ((), t)), h0, add_zero]
    rfl
  rw [FiniteDesign.E_congr _ h1, FiniteDesign.E_const, FiniteDesign.Cov_congr _ h2 h2,
    FiniteDesign.Cov_eq, FiniteDesign.E_const, FiniteDesign.E_const]
  ring

end Ex73

/-! ### Lemma 7 is false -/

namespace Ex74

/-- One unit, one cluster, `T = 9`, blocks of length `7`. -/
noncomputable abbrev S : Setup Unit Unit where
  T := 9
  ℓ := 7
  hℓ := by norm_num
  clus := fun _ => ()
  nb := fun _ => {()}
  self_mem := by simp
  q := 1 / 2
  hq0 := by norm_num
  hq1 := by norm_num

/-- The [initial law `δ₀`](goal). -/
def D0 : Unit → Bool → ℝ := fun _ s => if s then 0 else 1

lemma D0_isProb : ∀ i, IsProb (D0 i) := fun _ =>
  ⟨fun s => by unfold D0; split_ifs <;> norm_num, by simp [D0]⟩

/-- The [copy chain with `ρ = 1/2`](goal). -/
noncomputable def Mk : Markov S Bool :=
  copyChain S (1 / 2) (by norm_num) (by norm_num) D0 D0_isProb

/-- The [model of its conditional means](goal). -/
noncomputable def M : Model S Unit := Mk.meanModel

/-- The first round. -/
def t0 : Fin S.T := ⟨0, by decide⟩
/-- The last round (round 8). -/
def t8 : Fin S.T := ⟨8, by decide⟩
/-- The unit-round cell of the single unit in round 0. -/
def c0 : Unit × Fin S.T := ((), ⟨0, by decide⟩)
/-- The unit-round cell of the single unit in round 1. -/
def c1 : Unit × Fin S.T := ((), ⟨1, by decide⟩)

lemma col_eq (A : Unit × Fin S.T → Bool) (k : ℕ) (hk : k < 9) :
    Markov.col (S.treat A) k () = if k < 7 then A c0 else A c1 := by
  unfold Markov.col Setup.treat Setup.blk
  rw [dif_pos (show k < S.T from hk)]
  split_ifs with h7
  · unfold c0; congr 2; apply Fin.ext; show k / 7 = 0; omega
  · unfold c1; congr 2; apply Fin.ext; show k / 7 = 1; omega

lemma hM : M = Model.ofMean S (Mk.mean Mk.init) := rfl

lemma m_t0 (A : Unit × Fin S.T → Bool) :
    M.m () t0 (S.treat A) = if A c0 then 1 / 2 else 0 := by
  rw [hM, Model.ofMean_m]
  show Mk.mean D0 () t0 (S.treat A) = _
  unfold Mk
  rw [CopyChain.mean_eq, CopyChain.law_closed S _ _ D0 D0_isProb () (by simp [D0])]
  have h0 := col_eq A 0 (by norm_num)
  have ht : S.treat A () t0 = A c0 := rfl
  have hv : t0.val = 0 := rfl
  simp only [ht, hv, zero_add, Finset.sum_range_one, h0]
  cases A c0 <;> norm_num

lemma m_t8 (A : Unit × Fin S.T → Bool) :
    M.m () t8 (S.treat A) = if A c1 then 127 / 512 * (if A c0 then 1 else 0) + 3 / 4 else 0 := by
  rw [hM, Model.ofMean_m]
  show Mk.mean D0 () t8 (S.treat A) = _
  unfold Mk
  rw [CopyChain.mean_eq, CopyChain.law_closed S _ _ D0 D0_isProb () (by simp [D0])]
  have ht : S.treat A () t8 = A c1 := rfl
  have hv : t8.val = 8 := rfl
  simp only [ht, hv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    col_eq A 0 (by norm_num), col_eq A 1 (by norm_num), col_eq A 2 (by norm_num),
    col_eq A 3 (by norm_num), col_eq A 4 (by norm_num), col_eq A 5 (by norm_num),
    col_eq A 6 (by norm_num), col_eq A 7 (by norm_num), col_eq A 8 (by norm_num)]
  cases A c0 <;> cases A c1 <;> norm_num

lemma nb_eq (i : Unit) : S.nb i = {i} := by
  cases i; rfl

lemma g_t0 (A : Unit × Fin S.T → Bool) : S.gHT 0 () t0 A = if A c0 then 2 else -2 := by
  rw [S.gHT_zero_single (nb_eq ()) rfl]
  have : (S.clus (), S.blk t0) = c0 := by
    unfold c0; congr 1
  rw [this]

lemma g_t8 (A : Unit × Fin S.T → Bool) : S.gHT 0 () t8 A = if A c1 then 2 else -2 := by
  rw [S.gHT_zero_single (nb_eq ()) rfl]
  have : (S.clus (), S.blk t8) = c1 := by
    unfold c1; congr 1
  rw [this]

/-- [The conditional-mean part `Cov(g₀ m₀, g₈ m₈)` is `127/2048`](goal). -/
lemma cov_gm : S.design.Cov (fun A => S.gHT 0 () t0 A * M.m () t0 (S.treat A))
    (fun A => S.gHT 0 () t8 A * M.m () t8 (S.treat A)) = 127 / 2048 := by
  have hF : ∀ A, S.gHT 0 () t0 A * M.m () t0 (S.treat A)
      = (fun b : Bool => if b then (1 : ℝ) else 0) (A c0) := by
    intro A
    rw [m_t0, g_t0]; cases A c0 <;> norm_num
  have hG : ∀ A, S.gHT 0 () t8 A * M.m () t8 (S.treat A)
      = (fun a b : Bool => if b then 2 * (127 / 512 * (if a then (1 : ℝ) else 0) + 3 / 4) else 0)
          (A c0) (A c1) := by
    intro A
    rw [m_t8, g_t8]; cases A c0 <;> cases A c1 <;> norm_num
  rw [FiniteDesign.Cov_congr _ hF hG, FiniteDesign.Cov_eq]
  have hc : c0 ≠ c1 := by decide
  have e1 := S.E_pair hc (fun a b => (if a then (1 : ℝ) else 0)
    * (if b then 2 * (127 / 512 * (if a then (1 : ℝ) else 0) + 3 / 4) else 0))
  have e2 := S.E_cell c0 (fun b => if b then (1 : ℝ) else 0)
  have e3 := S.E_pair hc (fun a b : Bool =>
    if b then 2 * (127 / 512 * (if a then (1 : ℝ) else 0) + 3 / 4) else 0)
  simp only at e1 e2 e3
  rw [e1, e2, e3]
  simp [S]; norm_num

/-- **Lemma 7 fails already for the conditional means.** [In the mean model `Y = E[μ | W]`,
`Cov(Δ̂_0, Δ̂_8) = 127/2048 > 8ρ⁸`](goal). The paper's model is `cov_hD_exceeds_block_bound`. -/
theorem meanModel_cov_hD_eq :
    M.joint.Cov (M.hD 0 () t0) (M.hD 0 () t8) = 127 / 2048 := by
  rw [Model.cov_hD]
  have hcc : ∀ A, S.gHT 0 () t0 A * S.gHT 0 () t8 A * M.cc () t0 () t8 (S.treat A) = 0 := by
    intro A; rw [hM, Model.ofMean_cc, mul_zero]
  rw [FiniteDesign.E_congr _ hcc, FiniteDesign.E_const, zero_add, cov_gm]

/-- The [full model of the chain](goal) (`FullModel.lean`): random states, no noise. -/
noncomputable def MF : Model S ((Unit → Path Bool S.T) × (Unit × Fin S.T → Unit)) :=
  Mk.fullModel (fun _ => uniformDesign Unit) (fun _ _ => 0)

lemma hε0 : ∀ a : Unit × Fin S.T,
    (uniformDesign Unit).E ((fun (_ : Unit × Fin S.T) (_ : Unit) => (0 : ℝ)) a) = 0 :=
  fun _ => by simp [E_uniformDesign]

lemma MF_m (t : Fin S.T) (w : Unit → Fin S.T → Bool) : MF.m () t w = M.m () t w := by
  unfold MF
  rw [Markov.full_m _ _ _ hε0, hM, Model.ofMean_m]

/-- [`Cov(Y_0, Y_8 | W) = W_0 W_8 p_0(1 − p_0) ρ⁸ = W_0 W_8 / 1024`](goal). -/
lemma MF_cc (A : Unit × Fin S.T → Bool) :
    MF.cc () t0 () t8 (S.treat A) = if A c0 && A c1 then 1 / 1024 else 0 := by
  unfold MF Mk
  rw [CopyChain.full_cc S _ _ D0 D0_isProb _ _ hε0 () (show t0.val < t8.val by decide)]
  have hs := ((copyChain S (1 / 2) (by norm_num) (by norm_num) D0 D0_isProb).law_isProb
    D0_isProb () (S.treat A) 0).2
  simp only [Fintype.sum_bool] at hs
  have h1 := CopyChain.law_zero_true S (ρ := 1 / 2) (by norm_num) (by norm_num) D0 D0_isProb ()
    (S.treat A)
  rw [col_eq A 0 (by norm_num), if_pos (show (0 : ℕ) < 7 by norm_num)] at h1
  have ht0 : t0.val = 0 := rfl
  have h8 : t8.val - 0 = 8 := rfl
  have hw0 : S.treat A () t0 = A c0 := rfl
  have hw8 : S.treat A () t8 = A c1 := rfl
  rw [ht0] at ⊢
  rw [h8, hw0, hw8]
  have hf : (copyChain S (1 / 2) (by norm_num) (by norm_num) D0 D0_isProb).law D0 () (S.treat A) 0
      false = 1 - (copyChain S (1 / 2) (by norm_num) (by norm_num) D0 D0_isProb).law D0 ()
        (S.treat A) 0 true := by linarith
  rw [hf, h1]
  simp only [D0, if_true]
  cases A c0 <;> cases A c1 <;> norm_num

/-- **Lemma 7 is false.** [For the copy chain with random states (the paper's model, with
`ρ = 1/2` and no noise), the rounds `t = 0`, `t' = 8` lie in different blocks with
`t + ℓ < t' − r` (`r = 0`), yet `Cov(Δ̂_0, Δ̂_8) = 129/2048 > 8ρ^{|t' − t|} = 64/2048`](goal). -/
theorem cov_hD_exceeds_block_bound :
    Mk.Contraction (1 / 2) ∧ S.blk t0 ≠ S.blk t8 ∧ t0.val + S.ℓ < t8.val - 0 ∧
      MF.joint.Cov (MF.hD 0 () t0) (MF.hD 0 () t8) = 129 / 2048 ∧
      8 * (1 / 2 : ℝ) ^ (t8.val - t0.val) < 129 / 2048 := by
  refine ⟨CopyChain.contraction S _ _ D0 D0_isProb, by decide, by decide, ?_, by norm_num [t0, t8]⟩
  rw [Model.cov_hD]
  have h1 : ∀ A, S.gHT 0 () t0 A * S.gHT 0 () t8 A * MF.cc () t0 () t8 (S.treat A)
      = (fun a b : Bool => if a && b then (1 : ℝ) / 256 else 0) (A c0) (A c1) := by
    intro A
    rw [g_t0, g_t8, MF_cc]
    cases A c0 <;> cases A c1 <;> norm_num
  have h2 : ∀ (t : Fin S.T) A, S.gHT 0 () t A * MF.m () t (S.treat A)
      = S.gHT 0 () t A * M.m () t (S.treat A) := fun t A => by rw [MF_m]
  have hc : c0 ≠ c1 := by decide
  rw [FiniteDesign.E_congr _ h1,
    S.E_pair hc (fun a b : Bool => if a && b then (1 : ℝ) / 256 else 0),
      FiniteDesign.Cov_congr _ (h2 t0) (h2 t8), cov_gm]
  simp [S]; norm_num

end Ex74

/-! ### Lemma 1, Proposition 3 and Theorem 1 need independent initial states -/

namespace ExShared

variable (U : Type*) [Fintype U] [DecidableEq U]

/-- [`N` units, singleton clusters, no interference, `T = ℓ = 1`, fair design](goal). -/
noncomputable abbrev S : Setup U U where
  T := 1
  ℓ := 1
  hℓ := by norm_num
  clus := id
  nb := fun i => {i}
  self_mem := by simp
  q := 1 / 2
  hq0 := by norm_num
  hq1 := by norm_num

/-- The [initial laws given the latent state `θ`](goal): every unit starts in state `θ`. -/
def Dl : Bool → U → Bool → ℝ := fun θ _ s => if s = θ then 1 else 0

omit [Fintype U] [DecidableEq U] in
lemma Dl_isProb : ∀ θ i, IsProb (Dl U θ i) := fun θ _ =>
  ⟨fun s => by unfold Dl; split_ifs <;> norm_num, by cases θ <;> simp [Dl]⟩

/-- The [copy chain with `ρ = 1/2`](goal) (`copyChain`; its own initial law is not used). -/
noncomputable def Mk : Markov (S U) Bool :=
  copyChain (S U) (1 / 2) (by norm_num) (by norm_num) (Dl U false) (Dl_isProb U false)

/-- The [model](goal): `θ ~ Ber(1/2)`, all units start in state `θ` (a joint initial law, which
the paper's independence across units excludes), then move by independent copy-chain transitions;
`Y_i = S_i W_i`. -/
noncomputable def M : Model (S U) (Bool × (U → Path Bool (S U).T)) :=
  (Mk U).latentModel (uniformDesign Bool) (Dl U) (Dl_isProb U)

/-- The [only round](goal). -/
def t0 : Fin (S U).T := ⟨0, by norm_num⟩

omit [Fintype U] [DecidableEq U] in
lemma fin_eq (t : Fin (S U).T) : t = t0 U :=
  Fin.ext (by have : t.val < 1 := t.isLt; show t.val = 0; omega)

omit [Fintype U] [DecidableEq U] in
lemma treat_eq (A : U × Fin (S U).T → Bool) (i : U) (t : Fin (S U).T) :
    (S U).treat A i t = A (i, t0 U) := by
  show A ((S U).clus i, (S U).blk t) = _
  rw [fin_eq U ((S U).blk t)]
  rfl

omit [Fintype U] [DecidableEq U] in
lemma mean_eq (θ : Bool) (i : U) (w : U → Fin (S U).T → Bool) :
    (Mk U).mean (Dl U θ) i (t0 U) w
      = (if w i (t0 U) then 1 else 0)
        * (1 / 2 * (if θ then 1 else 0) + 1 / 2 * (if w i (t0 U) then 1 else 0)) := by
  unfold Mk
  rw [CopyChain.mean_eq', show (t0 U).val = 0 from rfl,
    CopyChain.law_zero_true' _ _ _ _ _ _ (Dl_isProb U θ)]
  have hc : Markov.col w 0 i = w i (t0 U) := by
    unfold Markov.col; rw [dif_pos (show 0 < (S U).T by norm_num)]; rfl
  rw [hc]
  cases θ <;> cases w i (t0 U) <;> simp [Dl] <;> norm_num

lemma m_eq (i : U) (t : Fin (S U).T) (w : U → Fin (S U).T → Bool) :
    (M U).m i t w = if w i t then 3 / 4 else 0 := by
  rw [fin_eq U t]
  unfold M
  rw [Markov.latent_m, E_uniformDesign]
  simp only [Fintype.sum_bool, mean_eq, Fintype.card_bool]
  cases w i (t0 U) <;> norm_num

/-- [Across units, `Cov(Y_i, Y_{i'} | W) = W_i W_{i'}/16`](goal): the shared start. -/
lemma cc_ne {i i' : U} (h : i ≠ i') (t t' : Fin (S U).T) (w : U → Fin (S U).T → Bool) :
    (M U).cc i t i' t' w = if w i t && w i' t' then 1 / 16 else 0 := by
  rw [fin_eq U t, fin_eq U t']
  unfold M
  rw [Markov.latent_cc_ne _ _ _ _ h, FiniteDesign.Cov_eq, E_uniformDesign, E_uniformDesign,
    E_uniformDesign]
  simp only [Fintype.sum_bool, mean_eq, Fintype.card_bool]
  cases w i (t0 U) <;> cases w i' (t0 U) <;> norm_num

lemma Y_sq (i : U) (t : Fin (S U).T) (w : U → Fin (S U).T → Bool) (e) :
    (M U).Y i t w e * (M U).Y i t w e = (M U).Y i t w e := by
  show (Mk U).μ i t _ _ * (Mk U).μ i t _ _ = (Mk U).μ i t _ _
  unfold Mk
  show (if _ then (1 : ℝ) else 0) * (if _ then (1 : ℝ) else 0) = (if _ then (1 : ℝ) else 0)
  split_ifs <;> norm_num

lemma cc_self (i : U) (t : Fin (S U).T) (w : U → Fin (S U).T → Bool) :
    (M U).cc i t i t w = if w i t then 3 / 16 else 0 := by
  rw [Model.cc_self_of_sq _ i t w (Y_sq U i t w), m_eq]
  cases w i t <;> norm_num

omit [Fintype U] [DecidableEq U] in
lemma window_eq (r : ℕ) (t : Fin (S U).T) : (S U).window r t = (S U).window 0 t := by
  ext s
  rw [Setup.mem_window, Setup.mem_window]
  have : s.val < 1 := s.isLt
  have : t.val < 1 := t.isLt
  omega

lemma expProb_eq_zero (r : ℕ) (a : Bool) (i : U) (t : Fin (S U).T) :
    (S U).expProb r a i t = (S U).expProb 0 a i t := by
  have hw := window_eq U r t
  simp only [Setup.expProb, Setup.X, Setup.Exposed, hw]

/-- [Every window is the single round, so `p^r_{ita} = 1/2` for every `r`](goal). -/
lemma expProb_half (r : ℕ) (a : Bool) (i : U) (t : Fin (S U).T) :
    (S U).expProb r a i t = 1 / 2 := by
  rw [expProb_eq_zero, (S U).expProb_zero_single rfl]
  cases a <;> norm_num [Setup.prob]

/-- [`gHT = ±2` by the unit's cell, for every radius](goal). -/
lemma gHT_eq (r : ℕ) (i : U) (t : Fin (S U).T) (A : U × Fin (S U).T → Bool) :
    (S U).gHT r i t A = if A (i, t0 U) then 2 else -2 := by
  have hw := window_eq U r t
  have hX : ∀ a, (S U).X r a i t ((S U).treat A) = (S U).X 0 a i t ((S U).treat A) := by
    intro a; simp only [Setup.X, Setup.Exposed, hw]
  have : (S U).gHT r i t A = (S U).gHT 0 i t A := by
    unfold Setup.gHT; rw [hX, hX, expProb_eq_zero U r true, expProb_eq_zero U r false]
  rw [this, (S U).gHT_zero_single rfl rfl, fin_eq U ((S U).blk t)]
  rfl

omit [Fintype U] in
lemma dep_iff (i i' : U) : (S U).Dep i i' ↔ i = i' := by
  simp [Setup.Dep]

lemma gm_eq (r : ℕ) (i : U) (A : U × Fin (S U).T → Bool) :
    (S U).gHT r i (t0 U) A * (M U).m i (t0 U) ((S U).treat A)
      = (fun b : Bool => if b then (3 : ℝ) / 2 else 0) (A (i, t0 U)) := by
  rw [gHT_eq, m_eq, treat_eq]
  cases A (i, t0 U) <;> norm_num

/-- **Cross-unit HT covariance.** [For `i ≠ i'` (not adjacent in the dependence graph),
`Cov(Δ̂_i, Δ̂_{i'}) = 1/16`](goal). -/
theorem cov_hD_ne (r : ℕ) {i i' : U} (h : i ≠ i') :
    (M U).joint.Cov ((M U).hD r i (t0 U)) ((M U).hD r i' (t0 U)) = 1 / 16 := by
  rw [Model.cov_hD]
  have h1 : ∀ A, (S U).gHT r i (t0 U) A * (S U).gHT r i' (t0 U) A
      * (M U).cc i (t0 U) i' (t0 U) ((S U).treat A)
      = (fun a b : Bool => if a && b then (1 : ℝ) / 4 else 0) (A (i, t0 U)) (A (i', t0 U)) := by
    intro A
    rw [gHT_eq, gHT_eq, cc_ne U h, treat_eq, treat_eq]
    cases A (i, t0 U) <;> cases A (i', t0 U) <;> norm_num
  have hc : (i, t0 U) ≠ (i', t0 U) := fun e => h (Prod.mk.inj e).1
  rw [FiniteDesign.E_congr _ h1,
    (S U).E_pair hc (fun a b : Bool => if a && b then (1 : ℝ) / 4 else 0),
    FiniteDesign.Cov_congr _ (gm_eq U r i) (gm_eq U r i'),
    (S U).cov_disj (Finset.disjoint_singleton.mpr hc)
      ((S U).readsOnly_cell (i, t0 U) (fun b : Bool => if b then (3 : ℝ) / 2 else 0))
      ((S U).readsOnly_cell (i', t0 U) (fun b : Bool => if b then (3 : ℝ) / 2 else 0))]
  simp; norm_num

/-- [`Var Δ̂_i = 15/16`](goal). -/
theorem var_hD (r : ℕ) (i : U) :
    (M U).joint.Cov ((M U).hD r i (t0 U)) ((M U).hD r i (t0 U)) = 15 / 16 := by
  rw [Model.cov_hD]
  have h1 : ∀ A, (S U).gHT r i (t0 U) A * (S U).gHT r i (t0 U) A
      * (M U).cc i (t0 U) i (t0 U) ((S U).treat A)
      = (fun b : Bool => if b then (3 : ℝ) / 4 else 0) (A (i, t0 U)) := by
    intro A
    rw [gHT_eq, cc_self, treat_eq]
    cases A (i, t0 U) <;> norm_num
  rw [FiniteDesign.E_congr _ h1, (S U).E_cell (i, t0 U)
    (fun b : Bool => if b then (3 : ℝ) / 4 else 0),
    FiniteDesign.Cov_congr _ (gm_eq U r i) (gm_eq U r i),
    FiniteDesign.Cov_eq]
  have h2 := (S U).E_cell (i, t0 U)
    (fun b : Bool => (if b then (3 : ℝ) / 2 else 0) * (if b then (3 : ℝ) / 2 else 0))
  have h3 := (S U).E_cell (i, t0 U) (fun b : Bool => if b then (3 : ℝ) / 2 else 0)
  simp only at h2 h3
  rw [h2, h3]
  simp; norm_num

lemma cov_hD_eq (r : ℕ) (i i' : U) :
    (M U).joint.Cov ((M U).hD r i (t0 U)) ((M U).hD r i' (t0 U))
      = 1 / 16 + (if i = i' then 14 / 16 else 0) := by
  by_cases h : i = i'
  · subst h; rw [var_hD, if_pos rfl]; norm_num
  · rw [cov_hD_ne U r h, if_neg h]; norm_num

lemma E_hD (r : ℕ) (i : U) : (M U).joint.E ((M U).hD r i (t0 U)) = 3 / 4 := by
  rw [Model.E_joint]
  have : ∀ A, ((M U).κ ((S U).treat A)).E (fun e => (M U).hD r i (t0 U) (A, e))
      = (fun b : Bool => if b then (3 : ℝ) / 2 else 0) (A (i, t0 U)) := fun A => by
    rw [Model.condE_hD, gm_eq]
  rw [FiniteDesign.E_congr _ this,
    (S U).E_cell (i, t0 U) (fun b : Bool => if b then (3 : ℝ) / 2 else 0)]
  simp; norm_num

lemma est_eq (r : ℕ) (z : (U × Fin (S U).T → Bool) × (Bool × (U → Path Bool (S U).T))) :
    (M U).est r z = ∑ i, (1 / (Fintype.card U : ℝ)) * (M U).hD r i (t0 U) z := by
  unfold Model.est
  have hu : (Finset.univ : Finset (Fin (S U).T)) = {t0 U} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact fin_eq U t
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu, Finset.sum_singleton]
  congr 1
  show 1 / ((Fintype.card U : ℝ) * ((1 : ℕ) : ℝ)) = _
  simp

lemma gate_eq [Nonempty U] : (M U).gate = 3 / 4 := by
  unfold Model.gate
  simp only [m_eq, if_true, Bool.false_eq_true, if_false, sub_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp

/-- **The estimator's variance** for [any radius](hyp:r): [`Var Δ̂^r = 1/16 + (14/16)/N`](goal),
which tends to `1/16`, not `0`, as `N → ∞`. -/
theorem var_est [Nonempty U] (r : ℕ) :
    (M U).joint.Var ((M U).est r) = 1 / 16 + 14 / 16 / (Fintype.card U : ℝ) := by
  rw [FiniteDesign.Var_congr _ (est_eq U r), FiniteDesign.Var_linear_comb _ Finset.univ
    (fun _ => 1 / (Fintype.card U : ℝ)) (fun i => (M U).hD r i (t0 U))]
  set c : ℝ := 1 / (Fintype.card U : ℝ)
  have hc : ∀ i j, c * c * (M U).joint.Cov ((M U).hD r i (t0 U)) ((M U).hD r j (t0 U))
      = c * c * (1 / 16) + (if i = j then c * c * (14 / 16) else 0) := by
    intro i j; rw [cov_hD_eq]; split_ifs <;> ring
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hc i j).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [c]
  field_simp

/-- [The estimator is unbiased here, so its MSE is its variance](goal). -/
theorem mse_est [Nonempty U] (r : ℕ) :
    (M U).joint.E (fun z => ((M U).est r z - (M U).gate) ^ 2)
      = 1 / 16 + 14 / 16 / (Fintype.card U : ℝ) := by
  have hE : (M U).joint.E ((M U).est r) = 3 / 4 := by
    rw [FiniteDesign.E_congr _ (est_eq U r), FiniteDesign.E_sum]
    rw [Finset.sum_congr rfl fun i _ => (FiniteDesign.E_const_mul _ _ _).trans
      (congrArg (fun x => 1 / (Fintype.card U : ℝ) * x) (E_hD U r i))]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [E_sq_sub_eq, var_est, hE, gate_eq]
  ring

/-- [`ρ = e^{−1/t_mix} = 1/2` with `t_mix = 1/ln 2 ≤ 2`](goal), so the radii `r = 2` and `r = 5`
used below satisfy the paper's `r ≥ t_mix`. -/
lemma tmix_facts : Real.exp (-1 / (1 / Real.log 2)) = 1 / 2 ∧ 1 / Real.log 2 ≤ 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · rw [show -1 / (1 / Real.log 2) = -Real.log 2 by field_simp, Real.exp_neg,
      Real.exp_log two_pos]
    norm_num
  · rw [div_le_iff₀ hl]
    linarith [Real.log_two_gt_d9]

/-- The [paper's `p^min_i = min_{t,a} p^r_{ita}`](goal) (there is one round). -/
noncomputable def pmin (r : ℕ) (i : U) : ℝ :=
  min ((S U).expProb r true i (t0 U)) ((S U).expProb r false i (t0 U))

lemma pmin_eq (r : ℕ) (i : U) : pmin U r i = 1 / 2 := by
  simp [pmin, expProb_half]

/-- [`N^{−2} Σ_{i≁i'} 1/√(p^min_i p^min_{i'}) = 2/N`](goal). -/
lemma pairSum_eq [Nonempty U] (r : ℕ) :
    (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ i', (if (S U).Dep i i'
        then 1 / Real.sqrt (pmin U r i * pmin U r i') else 0)
      = 2 / (Fintype.card U : ℝ) := by
  have hs : Real.sqrt ((1 : ℝ) / 2 * (1 / 2)) = 1 / 2 := Real.sqrt_mul_self (by norm_num)
  simp only [dep_iff, pmin_eq, hs, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **Proposition 3 needs independence across units.** With a shared initial state, which the
paper's assumptions exclude, its bound fails: [With `r = 2 ≥ t_mix`,
`σ = 0` and `N ≥ 755` units, `Var Δ̂^r` exceeds the paper's bound `8(1 + σ²)((r + ℓ)/T)
N^{−2} Σ_{i≁i'} 1/√(p^min_i p^min_{i'}) = 48/N`](goal). -/
theorem var_bound_lt_var_est [Nonempty U] (hN : 755 ≤ Fintype.card U) :
    8 * (1 + 0) * ((2 + (S U).ℓ : ℝ) / (S U).T) * ((1 / (Fintype.card U : ℝ) ^ 2)
        * ∑ i, ∑ i', (if (S U).Dep i i' then 1 / Real.sqrt (pmin U 2 i * pmin U 2 i') else 0))
      < (M U).joint.Var ((M U).est 2) := by
  rw [pairSum_eq, var_est]
  have hN' : (755 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h1 : (377 / 8 : ℝ) / Fintype.card U ≤ 377 / 8 / 755 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  have e : 8 * (1 + 0) * ((2 + (S U).ℓ : ℝ) / (S U).T) * (2 / (Fintype.card U : ℝ))
      = 377 / 8 / Fintype.card U + 14 / 16 / Fintype.card U := by
    simp; ring
  rw [e]
  norm_num at h1 ⊢
  linarith

/-- **Theorem 1 needs independence across units.** With a shared initial state, which the
paper's assumptions exclude, its bound fails: [With `r = 5 ≥ t_mix`, `σ = 0`
and `N ≥ 1624` units, `MSE(Δ̂^r)` exceeds the paper's bound `4e^{−2r/t_mix} + 8(1 + σ²)((r +
ℓ)/T) N^{−2} Σ_{i≁i'} 1/√(p^min_i p^min_{i'}) = 4ρ^{10} + 96/N`](goal). The squared-bias
term `4ρ^{2r}` is why `r = 2` does not suffice here. -/
theorem mse_bound_lt_mse_est [Nonempty U] (hN : 1624 ≤ Fintype.card U) :
    4 * (1 / 2 : ℝ) ^ (2 * 5) + 8 * (1 + 0) * ((5 + (S U).ℓ : ℝ) / (S U).T)
        * ((1 / (Fintype.card U : ℝ) ^ 2)
          * ∑ i, ∑ i', (if (S U).Dep i i' then 1 / Real.sqrt (pmin U 5 i * pmin U 5 i') else 0))
      < (M U).joint.E (fun z => ((M U).est 5 z - (M U).gate) ^ 2) := by
  rw [pairSum_eq, mse_est]
  have hN' : (1624 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h1 : (761 / 8 : ℝ) / Fintype.card U ≤ 761 / 8 / 1624 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  have e : 8 * (1 + 0) * ((5 + (S U).ℓ : ℝ) / (S U).T) * (2 / (Fintype.card U : ℝ))
      = 761 / 8 / Fintype.card U + 14 / 16 / Fintype.card U := by
    simp; ring
  rw [e]
  norm_num at h1 ⊢
  linarith

end ExShared

namespace Ex28

/-- **Lemma 1 needs independence across units**, which a shared initial state breaks. [Two units
with singleton clusters and no interference, copy chains mixing at rate `1/2`, started from one
shared state `θ ~ Ber(1/2)`: units `0` and `1` are not adjacent in the dependence graph, yet
`Cov(Δ̂_{0,0}, Δ̂_{1,0}) = 1/16`](goal). -/
theorem shared_state_dep_counterexample :
    (ExShared.Mk (Fin 2)).Contraction (1 / 2) ∧ ¬ (ExShared.S (Fin 2)).Dep 0 1 ∧
      (ExShared.M (Fin 2)).joint.Cov ((ExShared.M (Fin 2)).hD 0 0 (ExShared.t0 _))
        ((ExShared.M (Fin 2)).hD 0 1 (ExShared.t0 _)) = 1 / 16 :=
  ⟨CopyChain.contraction _ _ _ _ _, by rw [ExShared.dep_iff]; decide,
    ExShared.cov_hD_ne (Fin 2) 0 (by decide)⟩

end Ex28

/-! ### Caveat: equation `eq:p_min` can fail on a short horizon -/

namespace ExPmin

/-- One unit, `T = ℓ = 1`. -/
noncomputable abbrev S : Setup Unit Unit where
  T := 1
  ℓ := 1
  hℓ := by norm_num
  clus := fun _ => ()
  nb := fun _ => {()}
  self_mem := by simp
  q := 1 / 2
  hq0 := by norm_num
  hq1 := by norm_num

/-- **`eq:p_min` can fail when `T < r + ℓ`.** [With `T = ℓ = r = 1`, `p^r_{ita} = 1/2` for every
`a, t`, while `2^{−d_Π(i)(1 + ⌈r/ℓ⌉)} = 1/4`](goal): the window `[t − r, t]` is cut at round 0
and meets one block, not `1 + ⌈r/ℓ⌉`. A truncation artifact at small `t`, not an error in the
rates: `Setup.expProb_eq` gives `p = q_a^{|cells|}`, so equality holds whenever the window meets
`1 + ⌈r/ℓ⌉` blocks (`Setup.pmin_eq` for `T ≥ r + ℓ`), and `≥` (`Setup.expProb_ge`) always holds,
which is the direction the variance bound uses. -/
theorem pmin_ne (a : Bool) (t : Fin S.T) :
    S.expProb 1 a () t = 1 / 2 ∧ S.cdeg () = 1 ∧ (1 + (1 + S.ℓ - 1) / S.ℓ) = 2 ∧
      (1 / 2 : ℝ) ^ (S.cdeg () * (1 + (1 + S.ℓ - 1) / S.ℓ)) = 1 / 4 := by
  have hcells : S.cells 1 () t = {((), t)} := by
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    decide
  refine ⟨?_, by decide, by decide, by norm_num [Setup.cdeg, S]⟩
  rw [Setup.expProb_eq, hcells]
  cases a <;> simp [Setup.prob, S] <;> norm_num

end ExPmin

/-! ### Caveat: Corollary 4's count needs `D + 1` -/

omit [DecidableEq U] [Fintype K] in
/-- **The count in Corollary 4's proof with `D` in place of `D + 1` fails when `D = 0`.** For [a
setting without interference](hyp:hnb) (`nb i = {i}`: neighbourhoods are symmetric and have
`D + 1 = 1` member, so the maximum degree is `D = 0`), [the printed bound
`|{i' : i ≁ i'}| ≤ D · d_Π(i) · N_c` is `0`, but the count is at least `1` because every unit
depends on itself](goal). The corrected `Setup.card_dep_le` (factor `D + 1`) applies under the
same hypotheses. Immaterial to the rates for `D ≥ 1`, where `D + 1 ≤ 2D`. -/
theorem card_dep_bound_counterexample (S : Setup U K) (hnb : ∀ i, S.nb i = {i}) (i : U) (Nc : ℕ) :
    (∀ i j, j ∈ S.nb i ↔ i ∈ S.nb j) ∧ (∀ j, (S.nb j).card ≤ 0 + 1) ∧
      ¬ ((univ.filter (fun i' => S.Dep i i')).card ≤ 0 * S.cdeg i * Nc) := by
  refine ⟨fun a b => by simp [hnb, eq_comm], fun j => by simp [hnb], ?_⟩
  rw [zero_mul, zero_mul, Nat.le_zero, ← Ne, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨i, by simp [S.dep_refl i]⟩

/-! ### Proposition 1's second part does not shrink with `N` -/

namespace Ex22

variable (U)

/-- [`N` units, no interference, `T = ℓ = 1`](goal). -/
noncomputable abbrev S : Setup U U where
  T := 1
  ℓ := 1
  hℓ := by norm_num
  clus := id
  nb := fun i => {i}
  self_mem := by simp
  q := 1 / 2
  hq0 := by norm_num
  hq1 := by norm_num

/-- The [initial laws `δ_b`](goal). -/
def Dinit (b : Bool) : U → Bool → ℝ := fun _ s => if s = b then 1 else 0

omit [Fintype U] [DecidableEq U] in
lemma Dinit_isProb (b : Bool) : ∀ i, IsProb (Dinit U b i) := fun _ =>
  ⟨fun s => by unfold Dinit; split_ifs <;> norm_num, by cases b <;> simp [Dinit]⟩

/-- The [copy chain with rate `ρ`, started at `δ_b`](goal). -/
noncomputable def Mk (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (b : Bool) : Markov (S U) Bool :=
  copyChain (S U) ρ hρ0 hρ1 (Dinit U b) (Dinit_isProb U b)

omit [DecidableEq U] in
lemma gate_eq [Nonempty U] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (b : Bool) :
    (Mk U ρ hρ0 hρ1 b).meanModel.gate = ρ * (if b then 1 else 0) + (1 - ρ) := by
  unfold Model.gate
  have hT : (S U).T = 1 := rfl
  have hterm : ∀ (i : U) (t : Fin (S U).T),
      (Mk U ρ hρ0 hρ1 b).meanModel.m i t (fun _ _ => true)
        - (Mk U ρ hρ0 hρ1 b).meanModel.m i t (fun _ _ => false)
      = ρ * (if b then 1 else 0) + (1 - ρ) := by
    intro i t
    have ht : t = ⟨0, by show 0 < 1; norm_num⟩ := Fin.ext (by have : t.val < 1 := t.isLt; omega)
    subst ht
    simp only [Markov.meanModel, Model.ofMean_m, Mk]
    have hinit : (copyChain (S U) ρ hρ0 hρ1 (Dinit U b) (Dinit_isProb U b)).init = Dinit U b := rfl
    rw [hinit, CopyChain.mean_eq, CopyChain.mean_eq]
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, zero_mul, sub_zero]
    rw [CopyChain.law_zero_true]
    cases b <;> simp [Markov.col, Dinit]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [DecidableEq U] in
/-- **Proposition 1's second part fails.** [For every number of units `N ≥ 1` and every
`ρ ∈ [0, 1]`, starting all copy chains in state 0 rather than state 1 moves the GATE by exactly
`ρ`](goal); the paper's `O(t_mix log(NT)/(NT))` tends to 0 as `N → ∞` with `T = 1`. -/
theorem abs_sub_gate_eq [Nonempty U] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    |(Mk U ρ hρ0 hρ1 false).meanModel.gate - (Mk U ρ hρ0 hρ1 true).meanModel.gate| = ρ := by
  rw [gate_eq, gate_eq]
  simp only [Bool.false_eq_true, if_false, if_true, mul_zero, mul_one, zero_add]
  rw [show 1 - ρ - (ρ + (1 - ρ)) = -ρ by ring, abs_neg, abs_of_nonneg hρ0]

end Ex22

end JiaKallusYu

/-! ### Deprecated paper-numbered names -/

namespace JiaKallusYu.Ex73

@[deprecated (since := "2026-12-13")] alias lemma73_false := cov_exceeds_mixing_bound

end JiaKallusYu.Ex73

namespace JiaKallusYu.Ex74

@[deprecated (since := "2026-12-13")] alias lemma74_meanModel := meanModel_cov_hD_eq
@[deprecated (since := "2026-12-13")] alias lemma74_false := cov_hD_exceeds_block_bound

end JiaKallusYu.Ex74

namespace JiaKallusYu.ExShared

@[deprecated (since := "2026-12-13")] alias prop33_false := var_bound_lt_var_est
@[deprecated (since := "2026-12-13")] alias thm31_false := mse_bound_lt_mse_est

end JiaKallusYu.ExShared

namespace JiaKallusYu.Ex28

@[deprecated (since := "2026-12-13")] alias lemma28_false := shared_state_dep_counterexample

end JiaKallusYu.Ex28

namespace JiaKallusYu

@[deprecated (since := "2026-12-13")] alias cor36_count_false := card_dep_bound_counterexample

end JiaKallusYu

namespace JiaKallusYu.Ex22

@[deprecated (since := "2026-12-13")] alias prop22_gate_diff := abs_sub_gate_eq

end JiaKallusYu.Ex22
