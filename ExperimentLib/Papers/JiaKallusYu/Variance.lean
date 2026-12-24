/-
Jia, Kallus & Yu (arXiv:2312.15574v6), Appendix B and Theorem 1: bounds on the variance and
the MSE of the truncated HT estimator, for any rate `ρ < 1`, any radius `r` and any design
probability `q`. `Printed.lean` derives the bounds with the paper's constants from them.

Pairwise covariances of the HT terms `Δ̂_a`, `a = (i, t)` (`v_a = 1/p_{a1} + 1/p_{a0}`):

* `cov_mixDesign` (law of total covariance) and `cov_hD`:
  `Cov(Δ̂_a, Δ̂_b) = E[g_a g_b cc_{ab}(W)] + Cov(g_a m_a(W), g_b m_b(W))`.
* `abs_cov_hD_le_close` (Lemma 4, with a sharper constant): `|Cov(Δ̂_a, Δ̂_b)| ≤ M₂ √(v_a v_b)`.
  For the fair design `v = 2/p`, so this is `2(1 + σ²)/√(p_a p_b)`, half the paper's
  `4(1 + σ²)/√(p_a p_b)` (the events `X_{a1}`, `X_{a0}` are disjoint).
* `cov_hD_eq_zero_of_not_dep` (Lemma 1 in covariance form): if `i ≁ i'` fails, the covariance
  is zero. Needs `CondCov` (cross-unit conditional covariances vanish).
* `abs_cov_hD_le_far` (Lemma 7, repaired): if `t + ℓ + r ≤ t'` then
  `|Cov(Δ̂_{it}, Δ̂_{i't'})| ≤ 4ρ^{t'−t} [i = i'] + 8ρ^{t'−t−ℓ}`. The paper claims
  `8ρ^{t'−t}`; the decay can only start at the end of `t`'s block, and the claim is false
  (`Ex74.cov_hD_exceeds_block_bound`).

Assembly:

* `var_le_pairs`: `Var(Δ̂^r) ≤ (NT)^{−2} ∑_{a,b} β(a, b)` with `β = 0` off the dependence graph,
  `M₂ √(v_a v_b)` for `|t − t'| ≤ r + ℓ`, and `4ρ^{|t−t'|} + 8ρ^{|t−t'|−ℓ}` beyond.
* `var_le` (Proposition 3 with explicit terms): with `v_{it} ≤ V_i` for all `t`,
  `Var(Δ̂^r) ≤ ((2(r + ℓ) + 1)/T) M₂ N^{−2} ∑_{i≁i'} √(V_i V_{i'})
    + (24 ρ^{r+1}/((1 − ρ)T)) |{i ≁ i'}|/N²`.
  The paper's proof counts `r + ℓ` rounds within distance `r + ℓ` of `t`; there are up to
  `2(r + ℓ) + 1`. With the halved Lemma 4 constant the leading term for the fair design is
  `(4(r + ℓ) + 2)(1 + σ²)/T · N^{−2} ∑ 1/√(p_i p_{i'})`, below the paper's `8(r + ℓ)`.
* `mse_le` (Theorem 1 with explicit terms): `MSE ≤ 4ρ^{2r} + var_le`'s bound.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.JiaKallusYu.Bias
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib

set_option linter.unusedSectionVars false

namespace JiaKallusYu

/-! ### General finite-design facts -/

section General

variable {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]

/-- **Law of total covariance** for [a mixture design](hyp:M,D): [`Cov(X, Y) = E_θ Cov(X, Y | θ)
+ Cov_θ(E(X | θ), E(Y | θ))`](goal). -/
theorem cov_mixDesign (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) (X Y : Θ × Ω → ℝ) :
    (mixDesign M D).Cov X Y
      = M.E (fun θ => (D θ).Cov (fun ω => X (θ, ω)) (fun ω => Y (θ, ω)))
        + M.Cov (fun θ => (D θ).E (fun ω => X (θ, ω))) (fun θ => (D θ).E (fun ω => Y (θ, ω))) := by
  rw [FiniteDesign.Cov_eq, FiniteDesign.Cov_eq, E_mixDesign, E_mixDesign, E_mixDesign]
  simp only [FiniteDesign.Cov_eq]
  rw [FiniteDesign.E_sub]
  ring

/-- [The covariance is the mean of the centred left factor times the right one](goal). -/
lemma cov_eq_E_centered (D : FiniteDesign Ω) (X Y : Ω → ℝ) :
    D.Cov X Y = D.E (fun z => (X z - D.E X) * Y z) := by
  rw [FiniteDesign.Cov_eq]
  have : (fun z => (X z - D.E X) * Y z) = fun z => X z * Y z - D.E X * Y z := by
    funext z; ring
  rw [this, FiniteDesign.E_sub, FiniteDesign.E_const_mul]

/-- [`E[(X − c)²] = Var X + (E X − c)²`](goal). -/
lemma E_sq_sub_eq (D : FiniteDesign Ω) (X : Ω → ℝ) (c : ℝ) :
    D.E (fun z => (X z - c) ^ 2) = D.Var X + (D.E X - c) ^ 2 := by
  have : (fun z => (X z - c) ^ 2) = fun z => X z ^ 2 + ((-(2 * c)) * X z + c ^ 2) := by
    funext z; ring
  rw [this, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const, FiniteDesign.Var_eq]
  ring

end General

/-! ### Sums over rounds -/

section Rounds

/-- [Each gap value is taken by at most two rounds, so `∑_{t'} φ(|t − t'|) ≤ 2 ∑_{d < T} φ(d)`
for `φ ≥ 0`](goal). -/
lemma sum_gap_le {T : ℕ} (t : Fin T) (φ : ℕ → ℝ) (hφ : ∀ d, 0 ≤ φ d) :
    ∑ t' : Fin T, φ ((t.val - t'.val) + (t'.val - t.val))
      ≤ 2 * ∑ d ∈ range T, φ d := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun t' : Fin T => t.val ≤ t'.val)]
  have key : ∀ (s : Finset (Fin T)) (f : Fin T → ℕ), Set.InjOn f s → (∀ x ∈ s, f x < T) →
      (∀ x ∈ s, f x = (t.val - x.val) + (x.val - t.val)) →
      ∑ t' ∈ s, φ ((t.val - t'.val) + (t'.val - t.val)) ≤ ∑ d ∈ range T, φ d := by
    intro s f hf hlt heq
    rw [Finset.sum_congr rfl (fun x hx => by rw [← heq x hx]), ← Finset.sum_image hf]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hφ d)
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_range.mpr (hlt x hx)
  have h1 := key (univ.filter (fun t' : Fin T => t.val ≤ t'.val)) (fun x => x.val - t.val)
    (by intro x hx y hy h; simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hx hy
        exact Fin.ext (by simp only at h; omega))
    (fun x _ => by omega) (fun x hx => by simp at hx; omega)
  have h2 := key (univ.filter (fun t' : Fin T => ¬ t.val ≤ t'.val)) (fun x => t.val - x.val)
    (by intro x hx y hy h; simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hx hy
        exact Fin.ext (by simp only at h; omega))
    (fun x _ => by omega) (fun x hx => by simp at hx; omega)
  linarith

/-- [At most `2c + 1` rounds lie within distance `c` of `t`](goal). -/
lemma card_gap_le {T : ℕ} (t : Fin T) (c : ℕ) :
    (univ.filter (fun t' : Fin T => (t.val - t'.val) + (t'.val - t.val) ≤ c)).card ≤ 2 * c + 1 := by
  have h : (univ.filter (fun t' : Fin T => (t.val - t'.val) + (t'.val - t.val) ≤ c)).card
      ≤ (Finset.Icc (t.val - c) (t.val + c)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hx
      simp only [coe_Icc, Set.mem_Icc]
      omega
    · intro x _ y _ h; exact Fin.ext h
  rw [Nat.card_Icc] at h
  omega

/-- [`∑_{t' : |t−t'| > c} ρ^{|t−t'|−ℓ} ≤ 2ρ^{c+1−ℓ}/(1 − ρ)`](goal) for [`0 ≤ ρ < 1`](hyp:hρ0,hρ1)
and [`ℓ ≤ c`](hyp:hℓc). -/
lemma sum_far_le {T : ℕ} (t : Fin T) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {c ℓ : ℕ}
    (hℓc : ℓ ≤ c) :
    ∑ t' : Fin T, (if c < (t.val - t'.val) + (t'.val - t.val)
        then ρ ^ ((t.val - t'.val) + (t'.val - t.val) - ℓ) else 0)
      ≤ 2 * (ρ ^ (c + 1 - ℓ) / (1 - ρ)) := by
  refine (sum_gap_le t (fun d => if c < d then ρ ^ (d - ℓ) else 0)
    (fun d => by split_ifs <;> positivity)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Finset.sum_filter]
  calc ∑ d ∈ (range T).filter (fun d => c < d), ρ ^ (d - ℓ)
      = ∑ e ∈ ((range T).filter (fun d => c < d)).image (fun d => d - ℓ), ρ ^ e := by
        rw [Finset.sum_image]
        intro x hx y hy h
        simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hx hy
        simp only at h; omega
    _ ≤ ∑ e ∈ Finset.Ico (c + 1 - ℓ) T, ρ ^ e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => by positivity)
        intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        simp only [mem_filter, mem_range] at hd
        simp only [mem_Ico]; omega
    _ ≤ ρ ^ (c + 1 - ℓ) / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0 hρ1

end Rounds

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

namespace Setup

variable (S : Setup U K)

open Saturation
open ExperimentLib.Statistics.DesignBased (ReadsOnly E_mul_of_disjoint Cov_eq_zero_of_disjoint)

omit [Fintype U] [DecidableEq U] in
lemma E_mul_disj {R R' : Finset (K × Fin S.T)} (h : Disjoint R R')
    {F G : (K × Fin S.T → Bool) → ℝ}
    (hF : ReadsOnly (α := fun _ => Bool) R F) (hG : ReadsOnly (α := fun _ => Bool) R' G) :
    S.design.E (fun A => F A * G A) = S.design.E F * S.design.E G := by
  rw [S.design_eq]; exact E_mul_of_disjoint _ h hF hG

omit [Fintype U] [DecidableEq U] in
lemma cov_disj {R R' : Finset (K × Fin S.T)} (h : Disjoint R R')
    {F G : (K × Fin S.T → Bool) → ℝ}
    (hF : ReadsOnly (α := fun _ => Bool) R F) (hG : ReadsOnly (α := fun _ => Bool) R' G) :
    S.design.Cov F G = 0 := by
  rw [S.design_eq]; exact Cov_eq_zero_of_disjoint _ h hF hG

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma readsOnly_mul {R : Finset (K × Fin S.T)} {F G : (K × Fin S.T → Bool) → ℝ}
    (hF : ReadsOnly (α := fun _ => Bool) R F) (hG : ReadsOnly (α := fun _ => Bool) R G) :
    ReadsOnly (α := fun _ => Bool) R (fun A => F A * G A) := by
  intro A A' h; simp only [hF A A' h, hG A A' h]

/-- The [assignment with every cell of a block `≤ b` set to control](goal). -/
def trunc (b : ℕ) (A : K × Fin S.T → Bool) : K × Fin S.T → Bool :=
  fun c => if c.2.val ≤ b then false else A c

/-- The [HT variance factor `v_{it} = 1/p_{it1} + 1/p_{it0}`](goal). -/
noncomputable def vt (r : ℕ) (i : U) (t : Fin S.T) : ℝ :=
  1 / S.expProb r true i t + 1 / S.expProb r false i t

lemma vt_pos (r : ℕ) (i : U) (t : Fin S.T) : 0 < S.vt r i t := by
  unfold vt
  have := S.expProb_pos r true i t
  have := S.expProb_pos r false i t
  positivity

end Setup

/-- The [pairwise covariance bound `β(a, b)`](goal): zero off the dependence graph, `M₂ √(v_a v_b)`
within distance `r + ℓ`, `4ρ^{|t−t'|} + 8ρ^{|t−t'|−ℓ}` beyond. -/
noncomputable def _root_.JiaKallusYu.Setup.beta (S : Setup U K) (r : ℕ) (M2 ρ : ℝ) (i : U)
    (t : Fin S.T) (i' : U) (t' : Fin S.T) : ℝ :=
  if S.Dep i i' then
    (if Model.gap t t' ≤ r + S.ℓ then M2 * Real.sqrt (S.vt r i t * S.vt r i' t')
      else 4 * ρ ^ Model.gap t t' + 8 * ρ ^ (Model.gap t t' - S.ℓ))
  else 0

namespace Model

variable {S : Setup U K} {Ω : Type*} [Fintype Ω] (M : Model S Ω)

open Saturation
open ExperimentLib.Statistics.DesignBased (ReadsOnly E_mul_of_disjoint Cov_eq_zero_of_disjoint)

/-- [`Cov(Δ̂_a, Δ̂_b) = E[g_a g_b cc_{ab}] + Cov(g_a m_a, g_b m_b)`](goal). -/
theorem cov_hD (r : ℕ) (i : U) (t : Fin S.T) (i' : U) (t' : Fin S.T) :
    M.joint.Cov (M.hD r i t) (M.hD r i' t')
      = S.design.E (fun A => S.gHT r i t A * S.gHT r i' t' A * M.cc i t i' t' (S.treat A))
        + S.design.Cov (fun A => S.gHT r i t A * M.m i t (S.treat A))
            (fun A => S.gHT r i' t' A * M.m i' t' (S.treat A)) := by
  unfold joint
  rw [cov_mixDesign]
  congr 1
  · refine FiniteDesign.E_congr _ fun A => ?_
    unfold hD cc
    rw [FiniteDesign.Cov_const_mul_left (M.κ (S.treat A)) (S.gHT r i t A)
        (M.Y i t (S.treat A)) (fun ω => S.gHT r i' t' A * M.Y i' t' (S.treat A) ω),
      FiniteDesign.Cov_const_mul_right (M.κ (S.treat A)) (S.gHT r i' t' A)]
    ring
  · exact FiniteDesign.Cov_congr _ (fun A => M.condE_hD r i t A) (fun A => M.condE_hD r i' t' A)

/-- [`Var Δ̂_{it} ≤ M₂ v_{it}`](goal) under [conditional second moments at most
`M₂`](hyp:hM2). -/
theorem var_hD_le {M2 : ℝ} (hM2 : M.SecondMoment M2) (r : ℕ) (i : U) (t : Fin S.T) :
    M.joint.Var (M.hD r i t) ≤ M2 * S.vt r i t := by
  refine (Statistics.DesignBased.Var_le_E_sq _ _).trans ?_
  rw [E_joint]
  calc S.design.E (fun A => (M.κ (S.treat A)).E (fun e => M.hD r i t (A, e) ^ 2))
      = S.design.E (fun A => S.gHT r i t A ^ 2
          * (M.κ (S.treat A)).E (fun e => M.Y i t (S.treat A) e ^ 2)) := by
        refine FiniteDesign.E_congr _ fun A => ?_
        rw [← FiniteDesign.E_const_mul]
        exact FiniteDesign.E_congr _ fun e => by unfold hD; ring
    _ ≤ S.design.E (fun A => S.gHT r i t A ^ 2 * M2) :=
        FiniteDesign.E_mono _ fun A => mul_le_mul_of_nonneg_left (hM2 i t _) (sq_nonneg _)
    _ = M2 * S.vt r i t := by
        rw [FiniteDesign.E_mul_const, S.E_gHT_sq]; unfold Setup.vt; ring

/-- **Lemma 4 (covariance bound, with a sharper constant).** Under [conditional second moments at
most `M₂`](hyp:hM2), [`|Cov(Δ̂_{it}, Δ̂_{i't'})| ≤ M₂ √(v_{it} v_{i't'})`](goal). -/
theorem abs_cov_hD_le_close {M2 : ℝ} (hM2 : M.SecondMoment M2) (hM : 0 ≤ M2) (r : ℕ) (i : U)
    (t : Fin S.T) (i' : U) (t' : Fin S.T) :
    |M.joint.Cov (M.hD r i t) (M.hD r i' t')| ≤ M2 * Real.sqrt (S.vt r i t * S.vt r i' t') := by
  letI : MeasurableSpace ((K × Fin S.T → Bool) × Ω) := ⊤
  haveI : MeasurableSingletonClass ((K × Fin S.T → Bool) × Ω) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  refine (FiniteDesign.abs_Cov_le _ _ _).trans ?_
  have hv1 := S.vt_pos r i t
  have hv2 := S.vt_pos r i' t'
  have h1 := M.var_hD_le hM2 r i t
  have h2 := M.var_hD_le hM2 r i' t'
  calc Real.sqrt (M.joint.Var (M.hD r i t)) * Real.sqrt (M.joint.Var (M.hD r i' t'))
      ≤ Real.sqrt (M2 * S.vt r i t) * Real.sqrt (M2 * S.vt r i' t') :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = M2 * Real.sqrt (S.vt r i t * S.vt r i' t') := by
        rw [← Real.sqrt_mul (by positivity), show M2 * S.vt r i t * (M2 * S.vt r i' t')
          = M2 ^ 2 * (S.vt r i t * S.vt r i' t') by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hM]

/-- [`g_a m_a` reads only the cells of clusters meeting `nb i`](goal). -/
lemma readsOnly_gm_nbhd (hC : M.Causal) (r : ℕ) (i : U) (t : Fin S.T) :
    ReadsOnly (α := fun _ => Bool) (S.nbCells i)
      (fun A => S.gHT r i t A * M.m i t (S.treat A)) :=
  S.readsOnly_mul ((S.readsOnly_gHT r i t).mono (S.cells_subset_nbCells r i t))
    (S.readsOnly_nbhd i (M.m i t) fun w w' h => hC i t w w' fun j hj s _ => h j hj s)

/-- [`g_a m_a` reads only the cells of blocks `≤ blk t`](goal). -/
lemma readsOnly_gm_past (hC : M.Causal) (r : ℕ) (i : U) (t : Fin S.T) :
    ReadsOnly (α := fun _ => Bool) (S.pastCells (S.blk t).val)
      (fun A => S.gHT r i t A * M.m i t (S.treat A)) :=
  S.readsOnly_mul ((S.readsOnly_gHT r i t).mono (S.cells_subset_pastCells r i t))
    (S.readsOnly_past t (M.m i t) fun w w' h => hC i t w w' fun j _ s hs => h j s hs)

/-- **Lemma 1 (independence of far-apart units), covariance form.** Under [causal
means](hyp:hC) and [vanishing cross-unit conditional covariances](hyp:hcc), [if `i ≁ i'` fails
then `Cov(Δ̂_{it}, Δ̂_{i't'}) = 0`](goal). -/
theorem cov_hD_eq_zero_of_not_dep {ρ : ℝ} (hC : M.Causal) (hcc : M.CondCov ρ) (r : ℕ) {i i' : U}
    (hd : ¬ S.Dep i i') (t t' : Fin S.T) :
    M.joint.Cov (M.hD r i t) (M.hD r i' t') = 0 := by
  have hne := S.ne_of_not_dep hd
  rw [cov_hD]
  have h1 : S.design.E (fun A => S.gHT r i t A * S.gHT r i' t' A * M.cc i t i' t' (S.treat A))
      = 0 := by
    refine (FiniteDesign.E_congr _ fun A => ?_).trans (FiniteDesign.E_const _ 0)
    have := hcc i t i' t' (S.treat A) (fun h => hne (Prod.mk.inj h).1)
    rw [if_neg hne] at this
    have h0 : M.cc i t i' t' (S.treat A) = 0 := abs_nonpos_iff.mp this
    rw [h0, mul_zero]
  have hdisj : Disjoint (S.nbCells i) (S.nbCells i') := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Setup.nbCells, mem_filter, mem_univ, true_and] at h1 h2
    exact (Finset.disjoint_left.mp (not_not.mp hd)) h1 h2
  rw [h1, S.cov_disj hdisj (M.readsOnly_gm_nbhd hC r i t) (M.readsOnly_gm_nbhd hC r i' t')]
  ring

/-- **Lemma 7 (far-apart HT terms), repaired.** Under [means in `[0, 1]`](hyp:hB), [causal
means](hyp:hC), [decaying temporal interference](hyp:hmix) and [conditional covariance
decay](hyp:hcc) with [rate `ρ ≥ 0`](hyp:hρ), [if `t + ℓ + r ≤ t'`](hyp:htt) then
[`|Cov(Δ̂_{it}, Δ̂_{i't'})| ≤ 4ρ^{t'−t}[i = i'] + 8ρ^{t'−t−ℓ}`](goal). -/
theorem abs_cov_hD_le_far {ρ : ℝ} (hρ : 0 ≤ ρ) (hB : M.MeanBounded) (hC : M.Causal)
    (hmix : M.Mixing ρ) (hcc : M.CondCov ρ) (r : ℕ) (i : U) {t : Fin S.T} (i' : U)
    {t' : Fin S.T} (htt : t.val + S.ℓ + r ≤ t'.val) :
    |M.joint.Cov (M.hD r i t) (M.hD r i' t')|
      ≤ 4 * (if i = i' then ρ ^ (t'.val - t.val) else 0) + 8 * ρ ^ (t'.val - t.val - S.ℓ) := by
  have hℓ := S.hℓ
  set b := (S.blk t).val
  have hdisj := S.disjoint_past_future b
  have hpast := S.cells_subset_pastCells r i t
  have hfut := S.cells_subset_futureCells r i' htt
  have hgA : ReadsOnly (α := fun _ => Bool) (S.pastCells b) (fun A => |S.gHT r i t A|) :=
    ((S.readsOnly_gHT r i t).mono hpast).comp _
  have hgB : ReadsOnly (α := fun _ => Bool) (S.futureCells b) (fun A => |S.gHT r i' t' A|) :=
    ((S.readsOnly_gHT r i' t').mono hfut).comp _
  have hEgg : S.design.E (fun A => |S.gHT r i t A| * |S.gHT r i' t' A|) = 4 := by
    rw [S.E_mul_disj hdisj hgA hgB, S.E_abs_gHT, S.E_abs_gHT]; norm_num
  rw [cov_hD]
  -- the conditional-covariance part
  have hpart1 : |S.design.E (fun A => S.gHT r i t A * S.gHT r i' t' A * M.cc i t i' t' (S.treat A))|
      ≤ 4 * (if i = i' then ρ ^ (t'.val - t.val) else 0) := by
    have hne : (i, t) ≠ (i', t') := by
      intro h; have := congrArg (fun x => x.2.val) h; simp at this; omega
    have hgap : Model.gap t t' = t'.val - t.val := by unfold Model.gap; omega
    have hb : 0 ≤ (if i = i' then ρ ^ (t'.val - t.val) else 0) := by
      split_ifs <;> positivity
    calc _ ≤ S.design.E (fun A => |S.gHT r i t A * S.gHT r i' t' A * M.cc i t i' t' (S.treat A)|) :=
          FiniteDesign.abs_E_le_E_abs _ _
      _ ≤ S.design.E (fun A => |S.gHT r i t A| * |S.gHT r i' t' A|
            * (if i = i' then ρ ^ (t'.val - t.val) else 0)) := by
          refine FiniteDesign.E_mono _ fun A => ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := hcc i t i' t' (S.treat A) hne
          rwa [hgap] at this
      _ = 4 * (if i = i' then ρ ^ (t'.val - t.val) else 0) := by
          rw [FiniteDesign.E_mul_const, hEgg]
  -- the conditional-mean part
  set F : (K × Fin S.T → Bool) → ℝ := fun A => S.gHT r i t A * M.m i t (S.treat A)
  set n := t'.val - t.val - S.ℓ
  have hF : ReadsOnly (α := fun _ => Bool) (S.pastCells b) F := M.readsOnly_gm_past hC r i t
  have hG : ReadsOnly (α := fun _ => Bool) (S.futureCells b)
      (fun A => S.gHT r i' t' A * M.m i' t' (S.treat (S.trunc b A))) := by
    refine S.readsOnly_mul ((S.readsOnly_gHT r i' t').mono hfut) ?_
    intro A A' h
    have : S.trunc b A = S.trunc b A' := by
      funext c
      unfold Setup.trunc
      split_ifs with hc
      · rfl
      · exact h c (by simp [Setup.futureCells]; omega)
    simp only [this]
  have hδ : ∀ A, |M.m i' t' (S.treat A) - M.m i' t' (S.treat (S.trunc b A))| ≤ ρ ^ n := by
    intro A
    refine hmix i' t' n _ _ fun j _ s hs1 _ => ?_
    have hs : t.val + S.ℓ ≤ s.val := by omega
    have := S.blk_lt_of_le hs
    unfold Setup.treat Setup.trunc
    simp only
    rw [if_neg (by omega)]
  have hcov0 := S.cov_disj hdisj hF hG
  have hpart2 : |S.design.Cov F (fun A => S.gHT r i' t' A * M.m i' t' (S.treat A))|
      ≤ 8 * ρ ^ n := by
    have hsplit : S.design.Cov F (fun A => S.gHT r i' t' A * M.m i' t' (S.treat A))
        = S.design.Cov F (fun A => S.gHT r i' t' A
            * (M.m i' t' (S.treat A) - M.m i' t' (S.treat (S.trunc b A)))) := by
      have : (fun A => S.gHT r i' t' A
            * (M.m i' t' (S.treat A) - M.m i' t' (S.treat (S.trunc b A))))
          = fun A => S.gHT r i' t' A * M.m i' t' (S.treat A)
            - S.gHT r i' t' A * M.m i' t' (S.treat (S.trunc b A)) := by
        funext A; ring
      rw [this, FiniteDesign.Cov_sub_right, hcov0, sub_zero]
    rw [hsplit, cov_eq_E_centered]
    have hFc : ReadsOnly (α := fun _ => Bool) (S.pastCells b)
        (fun A => |F A - S.design.E F|) := hF.comp (fun x => |x - S.design.E F|)
    have hEF : S.design.E (fun A => |F A|) ≤ 2 := by
      rw [← S.E_abs_gHT r i t]
      refine FiniteDesign.E_mono _ fun A => ?_
      simp only [F, abs_mul]
      have := hB i t (S.treat A)
      rw [abs_of_nonneg this.1]
      exact mul_le_of_le_one_right (abs_nonneg _) this.2
    have hEc : S.design.E (fun A => |F A - S.design.E F|) ≤ 4 := by
      calc _ ≤ S.design.E (fun A => |F A| + |S.design.E F|) :=
            FiniteDesign.E_mono _ fun A => abs_sub _ _
        _ = S.design.E (fun A => |F A|) + |S.design.E F| := by
            rw [FiniteDesign.E_add, FiniteDesign.E_const]
        _ ≤ 2 + 2 := add_le_add hEF ((FiniteDesign.abs_E_le_E_abs _ _).trans hEF)
        _ = 4 := by norm_num
    calc _ ≤ S.design.E (fun A => |(F A - S.design.E F) * (S.gHT r i' t' A
            * (M.m i' t' (S.treat A) - M.m i' t' (S.treat (S.trunc b A))))|) :=
          FiniteDesign.abs_E_le_E_abs _ _
      _ ≤ S.design.E (fun A => |F A - S.design.E F| * |S.gHT r i' t' A| * ρ ^ n) := by
          refine FiniteDesign.E_mono _ fun A => ?_
          rw [abs_mul, abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hδ A) (by positivity)
      _ = S.design.E (fun A => |F A - S.design.E F|) * 2 * ρ ^ n := by
          rw [FiniteDesign.E_mul_const, S.E_mul_disj hdisj hFc hgB, S.E_abs_gHT]
      _ ≤ 4 * 2 * ρ ^ n := by
          have : 0 ≤ ρ ^ n := by positivity
          nlinarith
      _ = 8 * ρ ^ n := by ring
  calc _ ≤ |S.design.E (fun A => S.gHT r i t A * S.gHT r i' t' A * M.cc i t i' t' (S.treat A))|
        + |S.design.Cov F (fun A => S.gHT r i' t' A * M.m i' t' (S.treat A))| := abs_add_le _ _
    _ ≤ _ := add_le_add hpart1 hpart2

omit [Fintype Ω] in
omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma gap_comm (t t' : Fin S.T) : Model.gap t t' = Model.gap t' t := by unfold Model.gap; omega

/-- [Every pairwise covariance is bounded by `β`](goal). -/
@[nolint unusedArguments]
theorem abs_cov_hD_le_beta {ρ M2 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : M.MeanBounded)
    (hC : M.Causal) (hmix : M.Mixing ρ) (hcc : M.CondCov ρ) (hM2 : M.SecondMoment M2)
    (hM2' : 0 ≤ M2) (r : ℕ)
    (i : U) (t : Fin S.T) (i' : U) (t' : Fin S.T) :
    |M.joint.Cov (M.hD r i t) (M.hD r i' t')| ≤ S.beta r M2 ρ i t i' t' := by
  unfold Setup.beta
  by_cases hd : S.Dep i i'
  · rw [if_pos hd]
    split_ifs with hg
    · exact M.abs_cov_hD_le_close hM2 hM2' r i t i' t'
    · have h4 : ∀ (x : ℝ) (k : ℕ), (if i = i' then ρ ^ k else 0) ≤ ρ ^ k := by
        intro x k; split_ifs <;> first | exact le_rfl | positivity
      rcases lt_or_ge t.val t'.val with hlt | hge
      · have htt : t.val + S.ℓ + r ≤ t'.val := by unfold Model.gap at hg; omega
        have hgap : Model.gap t t' = t'.val - t.val := by unfold Model.gap; omega
        rw [hgap]
        have := M.abs_cov_hD_le_far hρ0 hB hC hmix hcc r i i' htt
        linarith [h4 0 (t'.val - t.val)]
      · have htt : t'.val + S.ℓ + r ≤ t.val := by unfold Model.gap at hg; omega
        have hgap : Model.gap t t' = t.val - t'.val := by unfold Model.gap; omega
        rw [hgap, FiniteDesign.Cov_comm]
        have := M.abs_cov_hD_le_far hρ0 hB hC hmix hcc r i' i htt
        have h4' : (if i' = i then ρ ^ (t.val - t'.val) else 0) ≤ ρ ^ (t.val - t'.val) := by
          split_ifs <;> first | exact le_rfl | positivity
        linarith
  · rw [if_neg hd, M.cov_hD_eq_zero_of_not_dep hC hcc r hd, abs_zero]

/-- The [estimator as one sum over unit-rounds](goal). -/
lemma est_eq (r : ℕ) (z : (K × Fin S.T → Bool) × Ω) :
    M.est r z = (1 / ((Fintype.card U : ℝ) * S.T)) * ∑ a : U × Fin S.T, M.hD r a.1 a.2 z := by
  unfold est; rw [Fintype.sum_prod_type' (f := fun i t => M.hD r i t z)]

/-- **Variance as a double sum of pairwise bounds.** [`Var(Δ̂^r) ≤ (NT)^{−2} ∑_{a,b} β(a, b)`](goal)
under the model hypotheses with [`0 ≤ ρ ≤ 1`](hyp:hρ0,hρ1). -/
theorem var_le_pairs {ρ M2 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : M.MeanBounded)
    (hC : M.Causal) (hmix : M.Mixing ρ) (hcc : M.CondCov ρ) (hM2 : M.SecondMoment M2)
    (hM2' : 0 ≤ M2) (r : ℕ) :
    M.joint.Var (M.est r) ≤ (1 / ((Fintype.card U : ℝ) * S.T)) ^ 2
      * ∑ a : U × Fin S.T, ∑ b : U × Fin S.T, S.beta r M2 ρ a.1 a.2 b.1 b.2 := by
  rw [FiniteDesign.Var_congr _ (M.est_eq r), FiniteDesign.Var_const_mul, ← FiniteDesign.Cov_self,
    FiniteDesign.Cov_sum_left]
  simp_rw [FiniteDesign.Cov_sum_right]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  exact (le_abs_self _).trans
    (M.abs_cov_hD_le_beta hρ0 hρ1 hB hC hmix hcc hM2 hM2' r a.1 a.2 b.1 b.2)

/-- [For fixed `(i, t)` and `i'`, the sum of `β` over `t'`](goal) is at most `(2(r+ℓ)+1) M₂
√(V_i V_{i'}) + 24ρ^{r+1}/(1 − ρ)` when [`i ≁ i'`](hyp:hd) and [`v_{it} ≤ V_i`](hyp:hV). -/
theorem sum_beta_le {ρ M2 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hM2 : 0 ≤ M2) (r : ℕ)
    (V : U → ℝ) (hV : ∀ i t, S.vt r i t ≤ V i) (i : U) (t : Fin S.T) (i' : U) :
    ∑ t' : Fin S.T, S.beta r M2 ρ i t i' t'
      ≤ if S.Dep i i' then
          (2 * (r + S.ℓ : ℝ) + 1) * (M2 * Real.sqrt (V i * V i'))
            + 24 * (ρ ^ (r + 1) / (1 - ρ))
        else 0 := by
  unfold Setup.beta
  by_cases hd : S.Dep i i'
  · simp only [if_pos hd]
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun t' : Fin S.T => Model.gap t t' ≤ r + S.ℓ)]
    have hnear : ∑ t' ∈ univ.filter (fun t' : Fin S.T => Model.gap t t' ≤ r + S.ℓ),
        (if Model.gap t t' ≤ r + S.ℓ then M2 * Real.sqrt (S.vt r i t * S.vt r i' t')
          else 4 * ρ ^ Model.gap t t' + 8 * ρ ^ (Model.gap t t' - S.ℓ))
        ≤ (2 * (r + S.ℓ : ℝ) + 1) * (M2 * Real.sqrt (V i * V i')) := by
      calc _ ≤ ∑ _t' ∈ univ.filter (fun t' : Fin S.T => Model.gap t t' ≤ r + S.ℓ),
              M2 * Real.sqrt (V i * V i') := by
            refine Finset.sum_le_sum fun t' ht' => ?_
            rw [mem_filter] at ht'
            rw [if_pos ht'.2]
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM2
            exact mul_le_mul (hV i t) (hV i' t') (S.vt_pos r i' t').le
              ((S.vt_pos r i t).le.trans (hV i t))
        _ = (univ.filter (fun t' : Fin S.T => Model.gap t t' ≤ r + S.ℓ)).card
              * (M2 * Real.sqrt (V i * V i')) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (r + S.ℓ : ℝ) + 1) * (M2 * Real.sqrt (V i * V i')) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := card_gap_le t (r + S.ℓ)
            unfold Model.gap
            exact_mod_cast this
    have hfar : ∑ t' ∈ univ.filter (fun t' : Fin S.T => ¬ Model.gap t t' ≤ r + S.ℓ),
        (if Model.gap t t' ≤ r + S.ℓ then M2 * Real.sqrt (S.vt r i t * S.vt r i' t')
          else 4 * ρ ^ Model.gap t t' + 8 * ρ ^ (Model.gap t t' - S.ℓ))
        ≤ 24 * (ρ ^ (r + 1) / (1 - ρ)) := by
      calc _ = ∑ t' ∈ univ.filter (fun t' : Fin S.T => r + S.ℓ < Model.gap t t'),
              (if Model.gap t t' ≤ r + S.ℓ then M2 * Real.sqrt (S.vt r i t * S.vt r i' t')
                else 4 * ρ ^ Model.gap t t' + 8 * ρ ^ (Model.gap t t' - S.ℓ)) := by
            congr 1; ext x; simp
        _ ≤ ∑ t' ∈ univ.filter (fun t' : Fin S.T => r + S.ℓ < Model.gap t t'),
              12 * ρ ^ (Model.gap t t' - S.ℓ) := by
            refine Finset.sum_le_sum fun t' ht' => ?_
            rw [mem_filter] at ht'
            rw [if_neg (by omega)]
            have : ρ ^ Model.gap t t' ≤ ρ ^ (Model.gap t t' - S.ℓ) :=
              pow_le_pow_of_le_one hρ0 hρ1.le (Nat.sub_le _ _)
            linarith
        _ = ∑ t' : Fin S.T, (if r + S.ℓ < Model.gap t t'
              then 12 * ρ ^ (Model.gap t t' - S.ℓ) else 0) := by rw [Finset.sum_filter]
        _ = 12 * ∑ t' : Fin S.T, (if r + S.ℓ < (t.val - t'.val) + (t'.val - t.val)
              then ρ ^ ((t.val - t'.val) + (t'.val - t.val) - S.ℓ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            unfold Model.gap
            split_ifs <;> ring
        _ ≤ 12 * (2 * (ρ ^ (r + S.ℓ + 1 - S.ℓ) / (1 - ρ))) :=
            mul_le_mul_of_nonneg_left (sum_far_le t hρ0 hρ1 (Nat.le_add_left _ _)) (by norm_num)
        _ = 24 * (ρ ^ (r + 1) / (1 - ρ)) := by
            rw [show r + S.ℓ + 1 - S.ℓ = r + 1 by omega]; ring
    linarith
  · simp [hd]

/-- **Proposition 3 (variance), with explicit terms.** Under the model hypotheses with [`0 ≤ ρ <
1`](hyp: hρ0,hρ1) and [`v_{it} ≤ V_i`](hyp:hV), [`Var(Δ̂^r) ≤ ((2(r+ℓ)+1)/T) M₂ N^{−2} ∑_{i≁i'}
√(V_i V_{i'}) + 24ρ^{r+1}/((1−ρ) T) · N^{−2} |{(i, i') : i ≁ i'}|`](goal). -/
theorem var_le {ρ M2 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : M.MeanBounded) (hC : M.Causal)
    (hmix : M.Mixing ρ) (hcc : M.CondCov ρ) (hM2 : M.SecondMoment M2) (hM2' : 0 ≤ M2) (r : ℕ)
    (V : U → ℝ) (hV : ∀ i t, S.vt r i t ≤ V i) :
    M.joint.Var (M.est r)
      ≤ (2 * (r + S.ℓ : ℝ) + 1) / S.T * M2 * ((1 / (Fintype.card U : ℝ) ^ 2)
          * ∑ i, ∑ i', (if S.Dep i i' then Real.sqrt (V i * V i') else 0))
        + 24 * (ρ ^ (r + 1) / (1 - ρ)) / S.T * ((1 / (Fintype.card U : ℝ) ^ 2)
          * ∑ i, ∑ i', (if S.Dep i i' then (1 : ℝ) else 0)) := by
  refine (M.var_le_pairs hρ0 hρ1.le hB hC hmix hcc hM2 hM2' r).trans ?_
  set N : ℝ := (Fintype.card U : ℝ)
  set Tr : ℝ := (S.T : ℝ)
  set G : U → U → ℝ := fun i i' => if S.Dep i i' then
      (2 * (r + S.ℓ : ℝ) + 1) * (M2 * Real.sqrt (V i * V i')) + 24 * (ρ ^ (r + 1) / (1 - ρ))
    else 0
  have hsum : ∑ a : U × Fin S.T, ∑ b : U × Fin S.T, S.beta r M2 ρ a.1 a.2 b.1 b.2
      ≤ Tr * ∑ i, ∑ i', G i i' := by
    calc _ = ∑ a : U × Fin S.T, ∑ i', ∑ t', S.beta r M2 ρ a.1 a.2 i' t' := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type']
      _ ≤ ∑ a : U × Fin S.T, ∑ i', G a.1 i' :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i' _ =>
            Model.sum_beta_le (S := S) hρ0 hρ1 hM2' r V hV a.1 a.2 i'
      _ = ∑ i, ∑ _t : Fin S.T, ∑ i', G i i' :=
          Fintype.sum_prod_type' (f := fun i (_ : Fin S.T) => ∑ i', G i i')
      _ = Tr * ∑ i, ∑ i', G i i' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hG : ∑ i, ∑ i', G i i'
      = (2 * (r + S.ℓ : ℝ) + 1) * M2 * ∑ i, ∑ i', (if S.Dep i i' then Real.sqrt (V i * V i') else 0)
        + 24 * (ρ ^ (r + 1) / (1 - ρ)) * ∑ i, ∑ i', (if S.Dep i i' then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [G]
    split_ifs <;> ring
  have hc : 0 ≤ (1 / (N * Tr)) ^ 2 := sq_nonneg _
  calc (1 / (N * Tr)) ^ 2 * ∑ a : U × Fin S.T, ∑ b : U × Fin S.T, S.beta r M2 ρ a.1 a.2 b.1 b.2
      ≤ (1 / (N * Tr)) ^ 2 * (Tr * ∑ i, ∑ i', G i i') := mul_le_mul_of_nonneg_left hsum hc
    _ = _ := by
        rw [hG]
        by_cases hT : Tr = 0
        · simp [hT]
        by_cases hN : N = 0
        · simp [hN]
        field_simp

/-- **Theorem 1 (MSE), with explicit terms.** Under the hypotheses of `var_le`, [`MSE(Δ̂^r) ≤
4ρ^{2r} + var_le`'s bound](goal). -/
theorem mse_le {ρ M2 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : M.MeanBounded) (hC : M.Causal)
    (hmix : M.Mixing ρ) (hcc : M.CondCov ρ) (hM2 : M.SecondMoment M2) (hM2' : 0 ≤ M2) (r : ℕ)
    (V : U → ℝ) (hV : ∀ i t, S.vt r i t ≤ V i) :
    M.joint.E (fun z => (M.est r z - M.gate) ^ 2)
      ≤ 4 * ρ ^ (2 * r)
        + ((2 * (r + S.ℓ : ℝ) + 1) / S.T * M2 * ((1 / (Fintype.card U : ℝ) ^ 2)
          * ∑ i, ∑ i', (if S.Dep i i' then Real.sqrt (V i * V i') else 0))
        + 24 * (ρ ^ (r + 1) / (1 - ρ)) / S.T * ((1 / (Fintype.card U : ℝ) ^ 2)
          * ∑ i, ∑ i', (if S.Dep i i' then (1 : ℝ) else 0))) := by
  rw [E_sq_sub_eq]
  have hb := M.bias_le hρ0 hmix r
  have hb2 : (M.joint.E (M.est r) - M.gate) ^ 2 ≤ 4 * ρ ^ (2 * r) := by
    have h0 : 0 ≤ 2 * ρ ^ r := by positivity
    calc _ = |M.joint.E (M.est r) - M.gate| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * ρ ^ r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = 4 * ρ ^ (2 * r) := by ring
  have hv := M.var_le hρ0 hρ1 hB hC hmix hcc hM2 hM2' r V hV
  linarith

end Model

end JiaKallusYu
