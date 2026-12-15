/-
Ogburn et al., dependency neighbourhoods and the variance of sums.

* `var_sum_eq_dep`, `var_sum_eq_ball`: the variance of a sum of summands that each depend on the
  node inputs within `r` hops is the sum of covariances over pairs within `2r` hops.
  `var_sum_le_dep` and `var_sum_le_ball` bound it by `B² n (Δ + 1)^{2r}`, the lower half of the
  §3.4 rate claim.
* `ballDepGraph`: under a product node design such summands form a dependency graph with
  neighbourhoods `B_{2r}(i)`. Independent node errors ((A4), (A5), or (A2b) and (A3b) in their
  joint form) give this dependency graph, which is what the CLT needs.
* `radius_counterexample`: under a stochastic intervention with i.i.d. covariates, the covariate
  component of the influence function at units `0` and `4` of a path has covariance `1/36`
  though `4 ∉ B₂(0)`.
* `latent_indep_of_far`, `latent_radius_counterexample`: a latent trait shared by units two hops
  apart satisfies (A3b) in its joint form, and the covariate summaries at distance four then have
  covariance `1/4` even under a static intervention. The appendix variance estimator, which sums
  over pairs within distance two, misses these terms.
-/
module

public import ExperimentLib.Statistics.DesignBased.DependencyVariance
public import ExperimentLib.Core.GraphBall
public import ExperimentLib.Papers.Ogburn.Moments
public import Causalean.Stat.FiniteDesign.ProductMeasure
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Mathlib.Probability.SteinMethod.DepGraphCLT

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### Dependency neighbourhoods (Appendix, proof of Theorem 1 and variance estimation) -/

section DepVar

variable {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω) {ι : Type*} [Fintype ι]

@[deprecated (since := "2026-12-13")]
alias var_sum_eq_dep := ExperimentLib.Statistics.DesignBased.Var_sum_eq_sum_nbhd

end DepVar

section NodeDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

omit [Fintype ι] in
/-- Units [more than `2r` hops apart](hyp:hij) have [disjoint radius-`r` balls](goal). -/
lemma disjoint_ball_of_not_mem (G : Graph ι) (r : ℕ) {i j : ι} (hij : j ∉ G.ball (2 * r) i) :
    Disjoint (G.ball r i) (G.ball r j) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  apply hij
  rw [two_mul]
  exact G.mem_ball_trans hui (G.mem_ball_comm.mp huj)

/-- **Dependency radius.** Under [a product node design](hyp:D) (independent node-level
errors), if [each summand `Uᵢ` depends only on the errors of the units within `r` hops of
`i`](hyp:hU), then [`Cov(Uᵢ, Uⱼ) = 0` for units more than `2r` hops apart](hyp:hij,goal).
`r = 1` gives the paper's dependency neighbourhoods (friends and friends of friends). -/
theorem cov_eq_zero_of_ball (G : Graph ι) (D : ∀ i, FiniteDesign (α i)) (r : ℕ)
    (U : ι → (∀ i, α i) → ℝ)
    (hU : ∀ i w w', (∀ k ∈ G.ball r i, w k = w' k) → U i w = U i w') {i j : ι}
    (hij : j ∉ G.ball (2 * r) i) : (prodDesign D).Cov (U i) (U j) = 0 :=
  FiniteDesign.Cov_prod_disjoint_zero D _ _ (disjoint_ball_of_not_mem G r hij) _ _ (hU i) (hU j)

/-- **The variance over the radius-`2r` neighbourhoods.** Under [a product node design](hyp:D)
and [summands that depend on radius-`r` balls](hyp:hU),
[`Var(∑ Uᵢ) = ∑ᵢ ∑_{j ∈ B_{2r}(i)} Cov(Uᵢ, Uⱼ)`](goal): summing only over pairs that share a
tie or a mutual contact (`r = 1`) is exact. -/
theorem var_sum_eq_ball (G : Graph ι) (D : ∀ i, FiniteDesign (α i)) (r : ℕ)
    (U : ι → (∀ i, α i) → ℝ)
    (hU : ∀ i w w', (∀ k ∈ G.ball r i, w k = w' k) → U i w = U i w') :
    (prodDesign D).Var (fun w => ∑ i, U i w)
      = ∑ i, ∑ j ∈ G.ball (2 * r) i, (prodDesign D).Cov (U i) (U j) :=
  Statistics.DesignBased.Var_sum_eq_sum_nbhd _ U _ fun _ _ hj => cov_eq_zero_of_ball G D r U hU hj

omit [Fintype ι] in
/-- **Ball sizes.** In [a graph with degrees at most `Δ`](hyp:hΔ), [`|B_r(i)| ≤ (Δ + 1)^r`](goal).
With `K = Δ + 1` the closed degree (the paper's convention `A_ii = 1`), the friends-of-friends
neighbourhood has `|D_i| ≤ K²`. -/
theorem card_ball_le (G : Graph ι) {Δ : ℕ} (hΔ : ∀ u, G.deg u ≤ Δ) (r : ℕ) (i : ι) :
    (G.ball r i).card ≤ (Δ + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc (G.ball (r + 1) i).card = ((G.ball r i).biUnion G.cnbhd).card := rfl
      _ ≤ ∑ u ∈ G.ball r i, (G.cnbhd u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G.ball r i, (Δ + 1) :=
        Finset.sum_le_sum fun u _ => by rw [G.card_cnbhd]; exact Nat.succ_le_succ (hΔ u)
      _ = (G.ball r i).card * (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ + 1) ^ r * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (r + 1) := (pow_succ _ _).symm

end NodeDesign


/-! ### Bounded summands: the variance is at most `B²` times the number of dependent pairs -/

section VarBound

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (P : FiniteDesign Ω) {ι : Type*} [Fintype ι]

@[deprecated (since := "2026-12-13")]
alias var_sum_le_dep := ExperimentLib.Statistics.DesignBased.Var_sum_le_sq_mul_sum_card

end VarBound

/-! ### The dependency graph of a product node design -/

section DepGraphBall

open MeasureTheory ProbabilityTheory
open Causalean.Mathlib.Probability.SteinMethod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]

/-- **Dependency neighbourhoods from radius-`r` summands.** Under [a product node design](hyp:D),
[summands that each depend only on the errors in the radius-`r` ball of their unit](hyp:hU) have
[a dependency graph in the strong sense Stein's method needs, with `D_i = B_{2r}(i)`](goal): the
summands indexed by two sets with no pair within `2r` hops are jointly independent. `r = 1`
gives the paper's "friends and friends of friends". -/
noncomputable def ballDepGraph (G : Graph ι) (D : ∀ i, FiniteDesign (α i)) (r : ℕ)
    (U : ι → (∀ i, α i) → ℝ)
    (hU : ∀ i w w', (∀ k ∈ G.ball r i, w k = w' k) → U i w = U i w') :
    DepGraph U (prodDesign D).toMeasure where
  G i j := j ∈ G.ball (2 * r) i
  decG := fun _ _ => inferInstance
  refl i := G.mem_ball_self _ i
  symm _ _ h := G.mem_ball_comm.mp h
  meas _ := measurable_of_countable _
  indep A B hAB := by
    refine indepFun_prodDesign_of_depends_on_disjoint_blocks D
      (S := A.biUnion (G.ball r)) (T := B.biUnion (G.ball r)) ?_ _ _ ?_ ?_
    · rw [Finset.disjoint_biUnion_left]
      intro a ha
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact disjoint_ball_of_not_mem G r (hAB a ha b hb)
    · intro w w' h
      funext k
      exact hU k w w' fun c hc => h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩)
    · intro w w' h
      funext k
      exact hU k w w' fun c hc => h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩)

/-- [The neighbourhoods of `ballDepGraph` are the radius-`2r` balls](goal). -/
lemma nbhd_ballDepGraph (G : Graph ι) (D : ∀ i, FiniteDesign (α i)) (r : ℕ)
    (U : ι → (∀ i, α i) → ℝ)
    (hU : ∀ i w w', (∀ k ∈ G.ball r i, w k = w' k) → U i w = U i w') (i : ι) :
    (ballDepGraph G D r U hU).nbhd i = G.ball (2 * r) i := by
  ext j
  rw [DepGraph.mem_nbhd_iff]
  rfl

/-- **The rate bound of §3.4 in variance form.** Under [a product node design](hyp:D), with
[summands bounded by `B`](hyp:hB) that [depend on radius-`r` balls](hyp:hU) of [a graph with
degrees at most `Δ`](hyp:hΔ), [`Var(∑ Uᵢ) ≤ B² n (Δ + 1)^{2r}`](goal). For `r = 1` and
`K = Δ + 1` this is `n²/Var(∑ Uᵢ) ≥ n/(B²K²)`, the paper's `C_n ≥ n/K²_max`; when the
summands reach two hops (`r = 2`, see `radius_counterexample`) it is only `n/(B²K⁴)`. -/
theorem var_sum_le_ball (G : Graph ι) (D : ∀ i, FiniteDesign (α i)) (r : ℕ)
    (U : ι → (∀ i, α i) → ℝ)
    (hU : ∀ i w w', (∀ k ∈ G.ball r i, w k = w' k) → U i w = U i w')
    {B : ℝ} (hB : ∀ i w, |U i w| ≤ B) {Δ : ℕ} (hΔ : ∀ u, G.deg u ≤ Δ) :
    (prodDesign D).Var (fun w => ∑ i, U i w)
      ≤ B ^ 2 * ((Fintype.card ι : ℝ) * ((Δ : ℝ) + 1) ^ (2 * r)) := by
  refine (Statistics.DesignBased.Var_sum_le_sq_mul_sum_card _ U (fun i => G.ball (2 * r) i)
    (fun _ _ hj => cov_eq_zero_of_ball G D r U hU hj) hB).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
  calc ∑ i, ((G.ball (2 * r) i).card : ℝ) ≤ ∑ _i : ι, ((Δ : ℝ) + 1) ^ (2 * r) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast card_ball_le G hΔ (2 * r) i
    _ = (Fintype.card ι : ℝ) * ((Δ : ℝ) + 1) ^ (2 * r) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end DepGraphBall

/-! ### The dependency radius of the covariate component -/

section Radius

/-- The [path `0 – 1 – 2 – 3 – 4`](goal). -/
def path5 : Graph (Fin 5) where
  N i := Finset.univ.filter fun j => (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  symm i j := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  irrefl i := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- A [0/1 covariate](goal). -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- [I.i.d. fair binary covariates `C₀, …, C₄`](goal) on the path. -/
noncomputable def coins5 : FiniteDesign (Fin 5 → Bool) := prodDesign fun _ => coin

/-- **The covariate component of the influence function under a stochastic intervention.**
Covariate summaries `W_k = ∑_{l ∈ N[k]} C_l`, the intervention draws `X*_k ~ Bernoulli(W_k/3)`
independently, `V*ᵢ = ∑_{k ∈ N[i]} X*_k` and `m(v, w) = v`. Then
[`f_C,i = E[m(V*ᵢ, Wᵢ) | C] = ∑_{k ∈ N[i]} W_k / 3`](goal), a function of the covariates within
two hops of `i`. -/
noncomputable def fCstoch (i : Fin 5) (w : Fin 5 → Bool) : ℝ :=
  ∑ k ∈ path5.cnbhd i, ∑ l ∈ path5.cnbhd k, bit (w l) / 3

lemma cov_bit_coins5 (j k : Fin 5) :
    coins5.Cov (fun w => bit (w j)) (fun w => bit (w k)) = if j = k then 1 / 4 else 0 := by
  split_ifs with hjk
  · subst hjk
    rw [FiniteDesign.Cov_self, FiniteDesign.Var_eq]
    unfold coins5
    rw [FiniteDesign.E_prod_apply (fun _ => coin) j (fun b => bit b ^ 2),
      FiniteDesign.E_prod_apply (fun _ => coin) j bit]
    simp [FiniteDesign.E, coin, bit, Fintype.sum_bool]
    norm_num
  · exact FiniteDesign.Cov_prod_disjoint_zero _ {j} {k}
      (Finset.disjoint_singleton.mpr hjk) _ _
      (fun w w' h => by rw [h j (Finset.mem_singleton_self j)])
      (fun w w' h => by rw [h k (Finset.mem_singleton_self k)])

/-- **The friends-of-friends neighbourhoods are too small for stochastic interventions.**
With [i.i.d. covariates (A5)](hyp:coins5) on [the path](hyp:path5), [unit `4` is outside the
friends-of-friends neighbourhood `D₀ = B₂(0)` of unit `0`, yet `Cov(f_C,0, f_C,4) = 1/36 ≠ 0`](goal):
both components depend on `C₂`. The covariate components have dependency radius `4`. -/
theorem radius_counterexample :
    (4 : Fin 5) ∉ path5.ball 2 0 ∧ coins5.Cov (fCstoch 0) (fCstoch 4) = 1 / 36 := by
  refine ⟨by decide, ?_⟩
  have h0 : fCstoch 0 = fun w => ∑ j, ![2 / 3, 2 / 3, 1 / 3, 0, 0] j * bit (w j) := by
    funext w
    have hc0 : path5.cnbhd 0 = {0, 1} := by decide
    have hc1 : path5.cnbhd 1 = {1, 0, 2} := by decide
    simp only [fCstoch, hc0, hc1, Fin.sum_univ_five]
    simp [Finset.sum_insert, Finset.sum_pair, hc0, hc1]
    ring
  have h4 : fCstoch 4 = fun w => ∑ j, ![0, 0, 1 / 3, 2 / 3, 2 / 3] j * bit (w j) := by
    funext w
    have hc4 : path5.cnbhd 4 = {4, 3} := by decide
    have hc3 : path5.cnbhd 3 = {3, 2, 4} := by decide
    simp only [fCstoch, hc4, hc3, Fin.sum_univ_five]
    simp [Finset.sum_insert, Finset.sum_pair, hc3, hc4]
    ring
  rw [h0, h4, FiniteDesign.Cov_linear_comb]
  simp only [cov_bit_coins5, Fin.sum_univ_five]
  simp
  norm_num


/-! ### Latent dependence doubles the radius even for static interventions -/

/-- The [error each covariate reads under latent dependence](goal): `C₃` copies `C₁`, so units
`1` and `3`, two hops apart, share a latent trait, as (A3b) allows. -/
def latentIdx : Fin 5 → Fin 5 := ![0, 1, 2, 1, 4]

/-- The [covariates](goal) `Cⱼ = ε_{latentIdx j}` with i.i.d. fair errors. -/
noncomputable def latentC (j : Fin 5) (w : Fin 5 → Bool) : ℝ := bit (w (latentIdx j))

/-- [Two covariates read the same error only if their units are within two hops](goal). -/
lemma latentIdx_near : ∀ i j : Fin 5, latentIdx i = latentIdx j → j ∈ path5.ball 2 i := by
  decide

open MeasureTheory ProbabilityTheory in
/-- **The latent law satisfies (A3b) in its strongest form.** For [any two sets of units no two
of which are within two hops](hyp:hIJ), [the two blocks of covariates are jointly
independent](goal). The covariates are also identically distributed (A3a). -/
theorem latent_indep_of_far (I J : Finset (Fin 5))
    (hIJ : ∀ i ∈ I, ∀ j ∈ J, j ∉ path5.ball 2 i) :
    IndepFun (fun w => fun k : I => latentC k w) (fun w => fun k : J => latentC k w)
      coins5.toMeasure := by
  refine indepFun_prodDesign_of_depends_on_disjoint_blocks (fun _ => coin)
    (S := I.image latentIdx) (T := J.image latentIdx) ?_ _ _ ?_ ?_
  · rw [Finset.disjoint_left]
    intro x hxI hxJ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxI
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxJ
    exact hIJ i hi j hj (latentIdx_near i j hji.symm)
  · intro w w' h
    funext k
    simp only [latentC]
    rw [h _ (Finset.mem_image_of_mem latentIdx k.2)]
  · intro w w' h
    funext k
    simp only [latentC]
    rw [h _ (Finset.mem_image_of_mem latentIdx k.2)]

/-- The [covariate summary](goal) `Wᵢ = ∑_{l ∈ N[i]} C_l` on the path. With a static
intervention and `m(v, w) = w`, `Wᵢ − E Wᵢ` is the covariate component `f_C,i`. -/
noncomputable def latentW (i : Fin 5) (w : Fin 5 → Bool) : ℝ :=
  ∑ l ∈ path5.cnbhd i, latentC l w

/-- **Latent dependence makes the covariate components dependent at four hops.** Under [the
latent law](hyp:latent_indep_of_far), which satisfies (A1), (A3a) and (A3b), [units `0` and `4` are
four hops apart, outside the friends-of-friends neighbourhood `D₀`, yet
`Cov(W₀, W₄) = Cov(C₁, C₃) = 1/4`](goal). So with a static intervention the paper's
neighbourhoods `D_i` are too small under (A3); they need radius four. -/
theorem latent_radius_counterexample :
    (4 : Fin 5) ∉ path5.ball 2 0 ∧ coins5.Cov (latentW 0) (latentW 4) = 1 / 4 := by
  refine ⟨by decide, ?_⟩
  have h0 : latentW 0 = fun w => ∑ j, ![1, 1, 0, 0, 0] j * bit (w j) := by
    funext w
    have hc0 : path5.cnbhd 0 = {0, 1} := by decide
    simp only [latentW, hc0, Fin.sum_univ_five]
    simp [Finset.sum_pair, latentC, latentIdx]
  have h4 : latentW 4 = fun w => ∑ j, ![0, 1, 0, 0, 1] j * bit (w j) := by
    funext w
    have hc4 : path5.cnbhd 4 = {4, 3} := by decide
    simp only [latentW, hc4, Fin.sum_univ_five]
    simp [Finset.sum_pair, latentC, latentIdx]
    ring
  rw [h0, h4, FiniteDesign.Cov_linear_comb]
  simp only [cov_bit_coins5, Fin.sum_univ_five]
  simp

end Radius

end Ogburn
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Ogburn

@[deprecated (since := "2026-12-13")] alias latent_A3b := latent_indep_of_far

end ExperimentLib.Ogburn
