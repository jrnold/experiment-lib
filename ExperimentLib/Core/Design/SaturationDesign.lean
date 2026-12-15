/-
M40a: randomized saturation designs (paper-independent).

A *randomized saturation design* (Hudgens & Halloran 2008; Baird et al. 2018; Egger et al.
2022) randomizes in two stages: each cluster draws a saturation level, independently across
clusters, and then the units of the cluster are randomized with that level's treatment
probability. Here a cluster `k` owns the *block* `(ℓₖ, zₖ)` of its level and its units'
assignments; the design is the product over clusters of the per-cluster mixtures
`mixDesign (sat k) (W k)` (`MixtureDesign.lean`), so any saturation distribution, any finite set
of levels and any within-cluster design are allowed.

* Statistics that read a set of blocks (`ReadsOnly`). Under any product design, functions of
  disjoint block sets factor (`E_mul_of_disjoint`) and are uncorrelated (`Cov_eq_zero_of_disjoint`).
  `blockDepGraph`: "the block sets meet" is a dependency graph. `var_sum_le_of_local`: a sum of
  `N` terms bounded by `b`, each meeting at most `m` others, has variance at most `N m b²`;
  `localMean_chebyshev` is the resulting consistency bound, and `localSum_clt` the central limit
  theorem (growing-degree Stein CLT of `Deps/GrowingDegreeCLT.lean`, Ross 2011 Thm 3.6) for
  bounded terms with `m⁴/N → 0` and a non-degenerate variance.
* The design (`satDesign`): `treat ω i` reads only its cluster's block (`treat_readsOnly`), the
  level marginal is `sat k` (`E_satDesign_level`), and a function of one block averages over the
  level first (`E_satDesign_block`). Bernoulli within clusters (`bernSatDesign`; the treatment
  probability is the level-average of `q`, `Pr_treat_bern`), complete randomization within
  clusters (`crSatDesign`), and Egger et al.'s design (`eggerDesign`: high or low w.p. 1/2, then
  Bernoulli(2/3) or Bernoulli(1/3); `Pr_treat_egger`).
* Within-cluster exchangeability (`E_treat_perm`): if every within-cluster design is invariant
  under relabelling the cluster's units (true for Bernoulli, `bernW_invariant`), the law of the
  assignment is invariant under any permutation that keeps units in their clusters.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Core.Design.MixtureDesign
public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Experimentation.DesignBased.Designs.Bernoulli
public import Causalean.Experimentation.DesignBased.Designs.CompleteRandomization
public import Causalean.Stat.FiniteDesign.ProductMeasure
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import ExperimentLib.Statistics.DesignBased.DependencyVariance
public import ExperimentLib.Statistics.DesignBased.Locality
public import ExperimentLib.Statistics.DesignBased.GrowingDegreeCLT
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (ReadsOnly E_mul_of_disjoint Cov_eq_zero_of_disjoint)

namespace ExperimentLib
namespace Saturation

/-! ### Statistics that read a set of blocks -/

section Blocks

variable {K : Type*} [Fintype K] [DecidableEq K] {α : K → Type*} [∀ k, Fintype (α k)]


open MeasureTheory ProbabilityTheory in
/-- The [dependency graph](goal) of [a family](hyp:X) under [a product design](hyp:D) when
[each member reads only the blocks `R i`](hyp:hX): `i` and `j` are adjacent iff `i = j` or their
block sets meet. -/
noncomputable def blockDepGraph [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ∀ k, FiniteDesign (α k)) (R : ι → Finset K) (X : ι → (∀ k, α k) → ℝ)
    (hX : ∀ i, ReadsOnly (R i) (X i)) :
    Causalean.Mathlib.Probability.SteinMethod.DepGraph X (prodDesign D).toMeasure where
  G i j := i = j ∨ ¬ Disjoint (R i) (R j)
  decG := Classical.decRel _
  refl i := Or.inl rfl
  symm i j h := h.elim (fun h => Or.inl h.symm) fun h => Or.inr fun hd => h hd.symm
  meas i := measurable_of_countable _
  indep A B hAB := by
    classical
    have hdisj : Disjoint (A.biUnion R) (B.biUnion R) := by
      rw [Finset.disjoint_biUnion_left]
      intro a ha
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      have := hAB a ha b hb
      push Not at this
      exact this.2
    exact indepFun_prodDesign_of_depends_on_disjoint_blocks _ hdisj _ _
      (fun w w' h => funext fun k => hX k w w' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))
      (fun w w' h => funext fun k => hX k w w' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))

/-- The number of members [`i` meets](goal): itself and those whose [block sets](hyp:R) meet
its own. -/
noncomputable def depCount {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ι → Finset K) (i : ι) :
    ℕ :=
  (univ.filter fun j => i = j ∨ ¬ Disjoint (R i) (R j)).card

@[deprecated (since := "2026-12-13")]
alias abs_Cov_le_sq := Statistics.DesignBased.abs_Cov_le_sq_of_abs_le

/-- **Variance of a local sum.** Under [a product design](hyp:D), if [each of `N` terms reads only
its blocks `R i`](hyp:hX), [is bounded by `b`](hyp:hb), and [meets at most `m` terms (itself
included)](hyp:hdeg), then [`Var(∑ᵢ Xᵢ) ≤ N m b²`](goal). -/
theorem var_sum_le_of_local {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ∀ k, FiniteDesign (α k))
    (R : ι → Finset K) (X : ι → (∀ k, α k) → ℝ) (hX : ∀ i, ReadsOnly (R i) (X i)) (b : ℝ)
    (hb : ∀ i ω, |X i ω| ≤ b) (m : ℕ) (hdeg : ∀ i, depCount R i ≤ m) :
    (prodDesign D).Var (fun ω => ∑ i, X i ω) ≤ (Fintype.card ι : ℝ) * m * b ^ 2 := by
  classical
  set Nb : ι → Finset ι := fun i => univ.filter fun j => i = j ∨ ¬ Disjoint (R i) (R j)
  have hzero : ∀ i j, j ∉ Nb i → (prodDesign D).Cov (X i) (X j) = 0 := by
    intro i j hj
    have : ¬ (i = j ∨ ¬ Disjoint (R i) (R j)) := fun h =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    push Not at this
    exact Cov_eq_zero_of_disjoint D this.2 (hX i) (hX j)
  refine (Statistics.DesignBased.Var_sum_le_sq_mul_sum_card _ X Nb hzero hb).trans ?_
  calc b ^ 2 * ∑ i, ((Nb i).card : ℝ) ≤ b ^ 2 * ∑ _i : ι, (m : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by exact_mod_cast hdeg i)
          (sq_nonneg b)
    _ = (Fintype.card ι : ℝ) * m * b ^ 2 := by simp [Finset.card_univ]; ring

/-- **Consistency bound (Chebyshev).** Under the hypotheses of `var_sum_le_of_local` and for
[a positive tolerance](hyp:hε), [the local mean `(1/N) ∑ᵢ Xᵢ` is `ε` away from its expectation
with probability at most `m b²/(N ε²)`](goal). -/
theorem localMean_chebyshev {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ∀ k, FiniteDesign (α k))
    (R : ι → Finset K) (X : ι → (∀ k, α k) → ℝ) (hX : ∀ i, ReadsOnly (R i) (X i)) (b : ℝ)
    (hb : ∀ i ω, |X i ω| ≤ b) (m : ℕ) (hdeg : ∀ i, depCount R i ≤ m)
    (hN : 0 < Fintype.card ι) {ε : ℝ} (hε : 0 < ε) :
    (prodDesign D).Pr (fun ω => ε ≤ |(1 / (Fintype.card ι : ℝ)) * ∑ i, X i ω
        - (prodDesign D).E (fun ω => (1 / (Fintype.card ι : ℝ)) * ∑ i, X i ω)|)
      ≤ m * b ^ 2 / (Fintype.card ι * ε ^ 2) := by
  set P := prodDesign D
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN' : 0 < N := by simp only [N]; exact_mod_cast hN
  refine (P.chebyshev _ hε).trans ?_
  rw [FiniteDesign.Var_const_mul]
  have hv := var_sum_le_of_local D R X hX b hb m hdeg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 / N) ^ 2 * P.Var (fun ω => ∑ i, X i ω) * (N * ε ^ 2)
      = P.Var (fun ω => ∑ i, X i ω) * ε ^ 2 / N := by
    field_simp
  rw [this, div_le_iff₀ hN']
  have hε2 : 0 < ε ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hv hε2.le]

open MeasureTheory ProbabilityTheory Filter Topology in
/-- **CLT for local sums under product designs.** Along [a sequence of product designs](hyp:D),
let [each of the `Nₙ > 0` terms](hyp:hN) [read only its blocks `Rₙ i`](hyp:hX), be [bounded by a
fixed `b`](hyp:hb), and [meet at most `mₙ` terms](hyp:hdeg) with [`mₙ⁴/Nₙ → 0`](hyp:hrate). If
[`Var(∑ᵢ Xₙᵢ) ≥ σ²_min Nₙ` with `σ_min > 0`](hyp:hσmin,hσ) (a non-degenerate variance of order `N`),
then [the standardized sum `(Sₙ − E Sₙ)/sd(Sₙ)` converges in distribution to `N(0, 1)`](goal): its
CDF converges pointwise to `Φ`. The proof is the growing-degree dependency-graph Stein CLT
(Ross 2011, Thm 3.6) on `blockDepGraph`. -/
theorem localSum_clt {K U : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] {α : ∀ n, K n → Type*}
    [∀ n k, Fintype (α n k)] (D : ∀ n k, FiniteDesign (α n k))
    (R : ∀ n, U n → Finset (K n)) (X : ∀ n, U n → (∀ k, α n k) → ℝ)
    (hX : ∀ n i, ReadsOnly (R n i) (X n i)) (b : ℝ) (hb : ∀ n i ω, |X n i ω| ≤ b)
    (m : ℕ → ℕ) (hdeg : ∀ n i, depCount (R n) i ≤ m n) (hN : ∀ n, 0 < Fintype.card (U n))
    (hrate : Tendsto (fun n => (m n : ℝ) ^ 4 / (Fintype.card (U n) : ℝ)) atTop (𝓝 0))
    (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ n, σmin ^ 2 * (Fintype.card (U n) : ℝ)
      ≤ (prodDesign (D n)).Var (fun ω => ∑ i, X n i ω)) :
    ∀ x : ℝ, Tendsto (fun n => (prodDesign (D n)).Pr (fun ω =>
      ((∑ i, X n i ω) - (prodDesign (D n)).E (fun ω => ∑ i, X n i ω))
        / Real.sqrt ((prodDesign (D n)).Var (fun ω => ∑ i, X n i ω)) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  classical
  let _ : ∀ n k, MeasurableSpace (α n k) := fun _ _ => ⊤
  have _ : ∀ n k, MeasurableSingletonClass (α n k) :=
    fun _ _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set Dn := fun n => prodDesign (D n)
  set S : ∀ n, (∀ k, α n k) → ℝ := fun n ω => ∑ i, X n i ω
  set N : ℕ → ℝ := fun n => (Fintype.card (U n) : ℝ)
  set sd : ℕ → ℝ := fun n => Real.sqrt ((Dn n).Var (S n))
  have hN' : ∀ n, 0 < N n := fun n => by simp only [N]; exact_mod_cast hN n
  have hb0 : 0 ≤ b := by
    have : Nonempty (U 0) := Fintype.card_pos_iff.mp (hN 0)
    obtain ⟨i⟩ := this
    have hne : Nonempty (∀ k, α 0 k) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := (Dn 0).p_sum
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact one_ne_zero this.symm
    obtain ⟨ω⟩ := hne
    exact (abs_nonneg _).trans (hb 0 i ω)
  -- the standard deviation is at least `σmin √N`
  have hlow : ∀ n, σmin * Real.sqrt (N n) ≤ sd n := fun n => by
    have h := Real.sqrt_le_sqrt (hσ n)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσmin.le] at h
    exact h
  have hsd : ∀ n, 0 < sd n := fun n =>
    lt_of_lt_of_le (mul_pos hσmin (Real.sqrt_pos.mpr (hN' n))) (hlow n)
  -- the standardized summands
  set X' : ∀ n, U n → (∀ k, α n k) → ℝ :=
    fun n i ω => (X n i ω - (Dn n).E (X n i)) / sd n
  have hX' : ∀ n i, ReadsOnly (R n i) (X' n i) := fun n i ω ω' h => by
    simp only [X']; rw [hX n i ω ω' h]
  set DG := fun n => blockDepGraph (D n) (R n) (X' n) (hX' n)
  have hdeg' : ∀ n i, ((DG n).nbhd i).card ≤ m n := fun n i => by
    refine le_trans (Finset.card_le_card fun j hj => ?_) (hdeg n i)
    rw [Causalean.Mathlib.Probability.SteinMethod.DepGraph.mem_nbhd_iff] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  set B : ℕ → ℝ := fun n => 2 * b / (σmin * Real.sqrt (N n))
  have hB : ∀ n, 0 ≤ B n := fun n => by positivity
  have hbound : ∀ n i ω, |X' n i ω| ≤ B n := by
    intro n i ω
    have hEX : |(Dn n).E (X n i)| ≤ b := (Dn n).abs_E_le (hb n i)
    have hnum : |X n i ω - (Dn n).E (X n i)| ≤ 2 * b :=
      (abs_sub _ _).trans (by linarith [hb n i ω])
    have hpos : 0 < σmin * Real.sqrt (N n) := mul_pos hσmin (Real.sqrt_pos.mpr (hN' n))
    simp only [X', B]
    rw [abs_div, abs_of_pos (hsd n), div_le_div_iff₀ (hsd n) hpos]
    calc |X n i ω - (Dn n).E (X n i)| * (σmin * Real.sqrt (N n))
        ≤ 2 * b * (σmin * Real.sqrt (N n)) := mul_le_mul_of_nonneg_right hnum hpos.le
      _ ≤ 2 * b * sd n := mul_le_mul_of_nonneg_left (hlow n) (by positivity)
  -- the standardized sum
  have hsum : ∀ n ω, ∑ i, X' n i ω = (S n ω - (Dn n).E (S n)) / sd n := fun n ω => by
    simp only [X', S]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, FiniteDesign.E_sum]
  have hmean : ∀ n i, (Dn n).E (X' n i) = 0 := fun n i => by
    simp only [X', div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, zero_mul]
  -- the rates
  set c1 : ℝ := (2 * b / σmin) ^ 4
  set c2 : ℝ := (2 * b / σmin) ^ 3
  have hrate1 : Tendsto (fun n => (m n : ℝ) ^ 3 * (Fintype.card (U n) : ℝ) * (B n) ^ 4)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => c1 * ((m n : ℝ) ^ 4 / (Fintype.card (U n) : ℝ))) atTop
        (𝓝 0) := by simpa using hrate.const_mul c1
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
    have hsN : Real.sqrt (N n) ^ 4 = N n ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hN' n).le]
    have h34 : (m n : ℝ) ^ 3 ≤ (m n : ℝ) ^ 4 := by
      rcases Nat.eq_zero_or_pos (m n) with h | h
      · simp [h]
      · exact pow_le_pow_right₀ (by exact_mod_cast h) (by norm_num)
    have heq : (m n : ℝ) ^ 3 * N n * B n ^ 4 = c1 * ((m n : ℝ) ^ 3 / N n) := by
      simp only [B, c1, div_pow, mul_pow, hsN]
      have := (hN' n).ne'
      have := hσmin.ne'
      field_simp
    change (m n : ℝ) ^ 3 * N n * B n ^ 4 ≤ c1 * ((m n : ℝ) ^ 4 / N n)
    rw [heq]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h34 (hN' n).le)
      (by positivity)
  have hrate2 : Tendsto (fun n => (m n : ℝ) ^ 2 * (Fintype.card (U n) : ℝ) * (B n) ^ 3)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => c2 * Real.sqrt ((m n : ℝ) ^ 4 / (Fintype.card (U n) : ℝ)))
        atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hrate).const_mul c2
      simpa using this
    refine hlim.congr fun n => ?_
    change c2 * Real.sqrt ((m n : ℝ) ^ 4 / N n) = (m n : ℝ) ^ 2 * N n * B n ^ 3
    have hsN : Real.sqrt (N n) ^ 3 = N n * Real.sqrt (N n) := by
      rw [pow_succ, sq, Real.mul_self_sqrt (hN' n).le]
    have hsq4 : Real.sqrt ((m n : ℝ) ^ 4 / N n) = (m n : ℝ) ^ 2 / Real.sqrt (N n) := by
      rw [Real.sqrt_div' _ (hN' n).le, show (m n : ℝ) ^ 4 = ((m n : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq4]
    simp only [B, c2, div_pow, mul_pow, hsN]
    have := (hN' n).ne'
    have := Real.sqrt_pos.mpr (hN' n)
    have := hσmin.ne'
    field_simp
  have hvar0 : ∀ n, 0 < (Dn n).Var (S n) := fun n =>
    Real.sqrt_pos.mp (hsd n)
  exact Statistics.DesignBased.design_cdf_clt_of_depGraph_growing Dn S hvar0 X' DG m hdeg' B hB
    hbound hrate1 hrate2 hmean hsum

end Blocks

/-! ### The design -/

section Design

variable {U K L : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] [Fintype L]

/-- The [units of cluster `k`](goal) under [the cluster map `cl`](hyp:cl). -/
abbrev Member (cl : U → K) (k : K) : Type _ := {i : U // cl i = k}

/-- The [block of cluster `k`](goal): its [saturation level](hyp:L) and the assignments of its
units under [the cluster map](hyp:cl). -/
abbrev Block (cl : U → K) (L : Type*) (k : K) : Type _ := L × (Member cl k → Bool)

/-- **The randomized saturation design** for [the cluster map `cl`](hyp:cl): every cluster `k`
independently draws a level from [its saturation distribution `sat k`](hyp:sat) and then
assigns its units by [the within-cluster design `W k ℓ` of that level](hyp:W). It is the product
over clusters of the per-cluster mixtures `mixDesign (sat k) (W k)`. -/
noncomputable def satDesign (cl : U → K) (sat : K → FiniteDesign L)
    (W : ∀ k, L → FiniteDesign (Member cl k → Bool)) : FiniteDesign (∀ k, Block cl L k) :=
  prodDesign fun k => mixDesign (sat k) (W k)

/-- [Unit `i`'s treatment](goal) in [a block assignment](hyp:ω). -/
def treat (cl : U → K) (ω : ∀ k, Block cl L k) (i : U) : Bool := (ω (cl i)).2 ⟨i, rfl⟩

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] [Fintype L] in
lemma treat_eq (cl : U → K) (ω : ∀ k, Block cl L k) {i : U} {k : K} (h : cl i = k) :
    treat cl ω i = (ω k).2 ⟨i, h⟩ := by
  subst h; rfl

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] [Fintype L] in
/-- [Unit `i`'s treatment reads only its cluster's block](goal). -/
lemma treat_readsOnly (cl : U → K) (i : U) :
    ReadsOnly (α := Block cl L) {cl i} (fun ω => treat cl ω i) := fun ω ω' h => by
  simp only [treat, h (cl i) (Finset.mem_singleton_self _)]

omit [Fintype U] [DecidableEq U] [Fintype K] [Fintype L] in
/-- **Locality transfers to blocks.** If [a function of the assignment](hyp:F) [depends only on
the units in `V`](hyp:hF), then [as a function of the blocks it reads only the clusters of
`V`](goal). -/
lemma readsOnly_treat (cl : U → K) {β : Type*} (V : Finset U) (F : (U → Bool) → β)
    (hF : ∀ z z' : U → Bool, (∀ j ∈ V, z j = z' j) → F z = F z') :
    ReadsOnly (α := Block cl L) (V.image cl) (fun ω => F (treat cl ω)) := fun ω ω' h =>
  hF _ _ fun j hj => by
    simp only [treat, h (cl j) (Finset.mem_image_of_mem cl hj)]

/-- **The block marginal.** Under [the saturation design](hyp:sat,W), [the expectation of a
function of cluster `k`'s block](goal) averages the within-cluster expectation over the level. -/
theorem E_satDesign_block (cl : U → K) (sat : K → FiniteDesign L)
    (W : ∀ k, L → FiniteDesign (Member cl k → Bool)) (k : K) (g : Block cl L k → ℝ) :
    (satDesign cl sat W).E (fun ω => g (ω k))
      = (sat k).E (fun l => (W k l).E (fun z => g (l, z))) := by
  unfold satDesign
  rw [FiniteDesign.E_prod_apply (fun k => mixDesign (sat k) (W k)) k g, E_mixDesign]

/-- [Cluster `k`'s level has law `sat k`](goal). -/
theorem E_satDesign_level (cl : U → K) (sat : K → FiniteDesign L)
    (W : ∀ k, L → FiniteDesign (Member cl k → Bool)) (k : K) (g : L → ℝ) :
    (satDesign cl sat W).E (fun ω => g (ω k).1) = (sat k).E g := by
  rw [E_satDesign_block cl sat W k (fun b => g b.1)]
  exact (sat k).E_congr fun l => (W k l).E_const (g l)

/-- [Unit `i`'s treatment probability](goal) is the level-average of the within-cluster
treatment probabilities. -/
theorem Pr_treat (cl : U → K) (sat : K → FiniteDesign L)
    (W : ∀ k, L → FiniteDesign (Member cl k → Bool)) (i : U) :
    (satDesign cl sat W).Pr (fun ω => treat cl ω i = true)
      = (sat (cl i)).E (fun l => (W (cl i) l).Pr (fun z => z ⟨i, rfl⟩ = true)) := by
  unfold FiniteDesign.Pr
  rw [← E_satDesign_block cl sat W (cl i)
    (fun b => FiniteDesign.ind (fun z : Member cl (cl i) → Bool => z ⟨i, rfl⟩ = true) b.2)]
  rfl

/-! #### Bernoulli and complete randomization within clusters -/

/-- [Bernoulli assignment within cluster `k` at level `ℓ`](goal): every unit is treated
independently with [probability `q ℓ`](hyp:q). -/
noncomputable def bernW (cl : U → K) (q : L → ℝ) (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1)
    (k : K) (l : L) : FiniteDesign (Member cl k → Bool) :=
  bernoulliDesign (fun _ => q l) (fun _ => hq0 l) (fun _ => hq1 l)

/-- The [saturation design with Bernoulli assignment within clusters](goal) ([the level-`ℓ`
treatment probability is `q ℓ`](hyp:q)). -/
noncomputable def bernSatDesign (cl : U → K) (sat : K → FiniteDesign L) (q : L → ℝ)
    (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1) : FiniteDesign (∀ k, Block cl L k) :=
  satDesign cl sat (bernW cl q hq0 hq1)

/-- Under [Bernoulli assignment within clusters](hyp:q), [unit `i` is treated with probability
`E[q(ℓ_{k_i})]`](goal). -/
theorem Pr_treat_bern (cl : U → K) (sat : K → FiniteDesign L) (q : L → ℝ)
    (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1) (i : U) :
    (bernSatDesign cl sat q hq0 hq1).Pr (fun ω => treat cl ω i = true) = (sat (cl i)).E q := by
  unfold bernSatDesign
  rw [Pr_treat]
  refine (sat (cl i)).E_congr fun l => ?_
  unfold bernW FiniteDesign.Pr FiniteDesign.ind
  simpa using bernoulliDesign_E_treat (U := Member cl (cl i)) (fun _ => q l) (fun _ => hq0 l)
    (fun _ => hq1 l) ⟨i, rfl⟩

/-- [Complete randomization within cluster `k` at level `ℓ`](goal): exactly [`m k ℓ`](hyp:m)
of its units are treated, all such sets equally likely. -/
noncomputable def crW (cl : U → K) (m : ∀ _ : K, L → ℕ)
    (hm : ∀ k l, m k l ≤ Fintype.card (Member cl k)) (k : K) (l : L) :
    FiniteDesign (Member cl k → Bool) :=
  (completeRandomization (m k l) (hm k l)).map (fun S x => decide (x ∈ S.1))

/-- The [saturation design with complete randomization within clusters](goal) (the reading of
Egger et al.'s "two-thirds of villages were randomly assigned"). -/
noncomputable def crSatDesign (cl : U → K) (sat : K → FiniteDesign L) (m : ∀ _ : K, L → ℕ)
    (hm : ∀ k l, m k l ≤ Fintype.card (Member cl k)) : FiniteDesign (∀ k, Block cl L k) :=
  satDesign cl sat (crW cl m hm)

/-- Under [complete randomization within clusters](hyp:m), [unit `i` is treated with probability
`E[m(ℓ)/n_k]`](goal). -/
theorem Pr_treat_cr (cl : U → K) (sat : K → FiniteDesign L) (m : ∀ _ : K, L → ℕ)
    (hm : ∀ k l, m k l ≤ Fintype.card (Member cl k)) (i : U) :
    (crSatDesign cl sat m hm).Pr (fun ω => treat cl ω i = true)
      = (sat (cl i)).E (fun l => (m (cl i) l : ℝ) / Fintype.card (Member cl (cl i))) := by
  unfold crSatDesign
  rw [Pr_treat]
  refine (sat (cl i)).E_congr fun l => ?_
  unfold crW
  rw [FiniteDesign.Pr_map, ← completeRandomization_incl (m (cl i) l) (hm (cl i) l) ⟨i, rfl⟩]
  exact FiniteDesign.Pr_congr _ _ _ fun S => by simp

/-- **Egger et al.'s design** (Lu, Shi & Ding's "Design Mechanism"): each cluster is high or low
saturation with probability `1/2`, then units are treated independently with probability `2/3`
(high) or `1/3` (low), for [a cluster map](hyp:cl). -/
noncomputable def eggerDesign (cl : U → K) : FiniteDesign (∀ k, Block cl Bool k) :=
  bernSatDesign cl (fun _ => coinDesign (1 / 2) (by norm_num) (by norm_num))
    (fun b => if b then 2 / 3 else 1 / 3) (fun b => by cases b <;> norm_num)
    (fun b => by cases b <;> norm_num)

/-- Under [Egger et al.'s design](hyp:cl), [every unit is treated with probability `1/2`](goal). -/
theorem Pr_treat_egger (cl : U → K) (i : U) :
    (eggerDesign cl).Pr (fun ω => treat cl ω i = true) = 1 / 2 := by
  unfold eggerDesign
  rw [Pr_treat_bern, coinDesign_E]
  norm_num

/-! #### Within-cluster exchangeability -/

/-- A [permutation of the units that keeps every unit in its cluster](hyp:hσ) restricted to
[cluster `k`](goal). -/
def memberPerm (cl : U → K) (σ : U ≃ U) (hσ : ∀ i, cl (σ i) = cl i) (k : K) :
    Member cl k ≃ Member cl k where
  toFun x := ⟨σ x.1, (hσ x.1).trans x.2⟩
  invFun x := ⟨σ.symm x.1, ((hσ (σ.symm x.1)).symm.trans (by rw [σ.apply_symm_apply])).trans x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- The [action of a cluster-preserving permutation on block assignments](goal). -/
def permBlocks (cl : U → K) (σ : U ≃ U) (hσ : ∀ i, cl (σ i) = cl i) :
    (∀ k, Block cl L k) ≃ (∀ k, Block cl L k) where
  toFun ω k := ((ω k).1, fun x => (ω k).2 (memberPerm cl σ hσ k x))
  invFun ω k := ((ω k).1, fun x => (ω k).2 ((memberPerm cl σ hσ k).symm x))
  left_inv ω := by funext k; ext x <;> simp
  right_inv ω := by funext k; ext x <;> simp

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] [Fintype L] in
lemma treat_permBlocks (cl : U → K) (σ : U ≃ U) (hσ : ∀ i, cl (σ i) = cl i)
    (ω : ∀ k, Block cl L k) (i : U) :
    treat cl (permBlocks cl σ hσ ω) i = treat cl ω (σ i) := by
  rw [treat_eq cl ω (hσ i)]
  rfl

/-- **Within-cluster exchangeability.** If [every within-cluster design is invariant under
relabelling the cluster's units](hyp:hW), then for [a permutation that keeps every unit in its
cluster](hyp:hσ), [the permuted assignment `(A_{σ(i)})ᵢ` has the same law as `(Aᵢ)ᵢ`](goal):
`E F(A ∘ σ) = E F(A)` for every `F`. -/
theorem E_treat_perm (cl : U → K) (sat : K → FiniteDesign L)
    (W : ∀ k, L → FiniteDesign (Member cl k → Bool))
    (hW : ∀ k l (τ : Member cl k ≃ Member cl k) (z : Member cl k → Bool),
      (W k l).p (fun x => z (τ x)) = (W k l).p z)
    (σ : U ≃ U) (hσ : ∀ i, cl (σ i) = cl i) (F : (U → Bool) → ℝ) :
    (satDesign cl sat W).E (fun ω => F (fun i => treat cl ω (σ i)))
      = (satDesign cl sat W).E (fun ω => F (treat cl ω)) := by
  set e := permBlocks (L := L) cl σ hσ
  have hp : ∀ ω, (satDesign cl sat W).p (e ω) = (satDesign cl sat W).p ω := fun ω => by
    unfold satDesign
    rw [prodDesign_p, prodDesign_p]
    refine Finset.prod_congr rfl fun k _ => ?_
    change (sat k).p (ω k).1 * (W k (ω k).1).p (fun x => (ω k).2 (memberPerm cl σ hσ k x))
      = (sat k).p (ω k).1 * (W k (ω k).1).p (ω k).2
    rw [hW]
  unfold FiniteDesign.E
  calc ∑ ω, (satDesign cl sat W).p ω * F (fun i => treat cl ω (σ i))
      = ∑ ω, (satDesign cl sat W).p (e ω) * F (treat cl (e ω)) :=
        Finset.sum_congr rfl fun ω _ => by
          rw [hp]
          congr 1
          congr 1
          funext i
          exact (treat_permBlocks cl σ hσ ω i).symm
    _ = ∑ ω, (satDesign cl sat W).p ω * F (treat cl ω) :=
        Equiv.sum_comp e (fun ω => (satDesign cl sat W).p ω * F (treat cl ω))

omit [Fintype K] [Fintype L] in
/-- [Bernoulli assignment with a common probability is invariant under relabelling](goal). -/
lemma bernW_invariant (cl : U → K) (q : L → ℝ) (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1)
    (k : K) (l : L) (τ : Member cl k ≃ Member cl k) (z : Member cl k → Bool) :
    (bernW cl q hq0 hq1 k l).p (fun x => z (τ x)) = (bernW cl q hq0 hq1 k l).p z := by
  unfold bernW bernoulliDesign
  rw [prodDesign_p, prodDesign_p]
  exact Equiv.prod_comp τ (fun x => (coinDesign (q l) (hq0 l) (hq1 l)).p (z x))

end Design

end Saturation
end ExperimentLib

/-! ### Deprecated names

`ReadsOnly` and its lemmas live in `Statistics/DesignBased/Locality`; these were `export`ed here
before JRN-696. They are `protected`, so `open ExperimentLib.Saturation` does not bring them into
scope next to the canonical names. -/

namespace ExperimentLib.Saturation

@[deprecated (since := "2026-12-13")]
protected alias ReadsOnly := Statistics.DesignBased.ReadsOnly
@[deprecated (since := "2026-12-13")]
protected alias ReadsOnly.mono := Statistics.DesignBased.ReadsOnly.mono
@[deprecated (since := "2026-12-13")]
protected alias ReadsOnly.comp := Statistics.DesignBased.ReadsOnly.comp
@[deprecated (since := "2026-12-13")]
protected alias E_mul_of_disjoint := Statistics.DesignBased.E_mul_of_disjoint
@[deprecated (since := "2026-12-13")]
protected alias Cov_eq_zero_of_disjoint := Statistics.DesignBased.Cov_eq_zero_of_disjoint

end ExperimentLib.Saturation
