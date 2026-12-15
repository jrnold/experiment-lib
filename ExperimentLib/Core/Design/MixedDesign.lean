/-
The mixed randomization design (paper-independent): the clusters of a clustering are split at
random between a *cluster arm*, where whole clusters are randomized, and a *Bernoulli arm*,
where units are randomized one by one. This is Definition 2 of Jiang & Wang
(arXiv:2309.00141 v2), with their arm estimators (eqs. (4a)–(4b)), which divide by the
*expected* arm size. The design is a product of independent coins on `Site C U`: an arm flag
and a cluster coin per cluster, and a unit coin per unit.

Also here: a weighted linear interference model `wlinOutcome` with separate spillover
coefficients for treated and control units (Jiang & Wang's Assumption 1 is `φ₁ = φ₀ = γ`),
the exact expectations of both arm estimators under it, and the exact variances and covariance
of the arm estimators without interference.
-/
module

public import ExperimentLib.Results.Variance
public import Causalean.Experimentation.DesignBased.ProductBlock
public import Causalean.Experimentation.DesignBased.Designs.BernoulliMoments

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Mixed

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [independent coins of the mixed design](goal) for [clusters](hyp:C) and
[units](hyp:U): an arm flag and a cluster coin for each cluster, and a coin for each unit. -/
abbrev Site (C U : Type*) := C ⊕ (C ⊕ U)

/-- The [arm flag of cluster `c`](goal) (true: [the cluster](hyp:c) is in the cluster arm). -/
def armSite (c : C) : Site C U := Sum.inl c

/-- The [coin shared by all units of cluster `c`](goal) when [the cluster](hyp:c) is in the
cluster arm. -/
def coinSite (c : C) : Site C U := Sum.inr (Sum.inl c)

/-- The [own coin of unit `i`](goal), used when [the unit](hyp:i)'s cluster is in the
Bernoulli arm. -/
def unitSite (i : U) : Site C U := Sum.inr (Sum.inr i)

/-- The [success probability of each site](goal): [`q`](hyp:q) for arm flags, [`p`](hyp:p)
for treatment coins. -/
def siteProb (q p : ℝ) : Site C U → ℝ := Sum.elim (fun _ => q) (fun _ => p)

/-- For [an arm probability `q`](hyp:q,hq0,hq1) and [a treatment probability
`p`](hyp:p,hp0,hp1), the [mixed randomization design](goal): all sites are independent coins
(Jiang & Wang, Definition 2). -/
noncomputable def mixedDesign (q p : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : FiniteDesign (Site C U → Bool) :=
  bernoulliDesign (siteProb q p)
    (fun s => by cases s <;> simp [siteProb, hq0, hp0])
    (fun s => by cases s <;> simp [siteProb, hq1, hp1])

/-- For [a clustering](hyp:clus) and [a realization of the sites](hyp:ω), the [unit-level
treatment assignment](goal): a unit in the cluster arm takes its cluster's coin, a unit in
the Bernoulli arm its own coin. -/
def assign (clus : U → C) (ω : Site C U → Bool) : U → Bool :=
  fun i => if ω (armSite (clus i)) then ω (coinSite (clus i)) else ω (unitSite i)

/-- The [cluster-arm indicator `w̃ᵢ`](goal) of [unit `i`](hyp:i) under [a
clustering](hyp:clus). -/
def armInd (clus : U → C) (i : U) (ω : Site C U → Bool) : ℝ := treatInd (armSite (clus i)) ω

/-- The [treatment indicator `zᵢ`](goal) of [unit `i`](hyp:i) under [a
clustering](hyp:clus). -/
def zInd (clus : U → C) (i : U) (ω : Site C U → Bool) : ℝ := if assign clus ω i then 1 else 0

/-- The [Horvitz–Thompson weight](goal) `x/p − (1−x)/(1−p)` of [a treatment
indicator](hyp:x) at [treatment probability `p`](hyp:p). -/
noncomputable def htw (p x : ℝ) : ℝ := x / p - (1 - x) / (1 - p)

/-- For [arm and treatment probabilities](hyp:q,p), [a clustering](hyp:clus) and [potential
outcomes](hyp:μ), the [cluster-arm estimator `τ̂_c`](goal) of Jiang & Wang, eq. (4a):
`(1/(nq)) ∑ᵢ w̃ᵢ (zᵢ/p − (1−zᵢ)/(1−p)) Yᵢ(z)`. -/
noncomputable def tauC (q p : ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (ω : Site C U → Bool) : ℝ :=
  (1 / ((Fintype.card U : ℝ) * q)) *
    ∑ i, armInd clus i ω * htw p (zInd clus i ω) * μ i (assign clus ω)

/-- For [arm and treatment probabilities](hyp:q,p), [a clustering](hyp:clus) and [potential
outcomes](hyp:μ), the [Bernoulli-arm estimator `τ̂_b`](goal) of Jiang & Wang, eq. (4b):
`(1/(n(1−q))) ∑ᵢ (1 − w̃ᵢ)(zᵢ/p − (1−zᵢ)/(1−p)) Yᵢ(z)`. -/
noncomputable def tauB (q p : ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (ω : Site C U → Bool) : ℝ :=
  (1 / ((Fintype.card U : ℝ) * (1 - q))) *
    ∑ i, (1 - armInd clus i ω) * htw p (zInd clus i ω) * μ i (assign clus ω)

/-- The [mixed estimator](goal) `ρ τ̂_c + (1 − ρ) τ̂_b` (Jiang & Wang, Definition 3) with [a
fixed weight `ρ`](hyp:ρ). -/
noncomputable def tauM (q p ρ : ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (ω : Site C U → Bool) : ℝ :=
  ρ * tauC q p clus μ ω + (1 - ρ) * tauB q p clus μ ω

/-- The [weighted linear interference model](goal)
`Yᵢ(z) = αᵢ + βᵢ zᵢ + (φ₁ zᵢ + φ₀ (1 − zᵢ)) ∑ⱼ vᵢⱼ zⱼ` with [interference weights](hyp:v),
[baselines](hyp:α), [direct effects](hyp:β) and spillover coefficients for [treated](hyp:φ₁)
and [control](hyp:φ₀) units. Jiang & Wang's Assumption 1 (eq. (1)) is `φ₁ = φ₀ = γ`. -/
noncomputable def wlinOutcome (v : U → U → ℝ) (α β : U → ℝ) (φ₁ φ₀ : ℝ) :
    U → (U → Bool) → ℝ := fun i z =>
  let D : ℝ := if z i then 1 else 0
  α i + β i * D + (φ₁ * D + φ₀ * (1 - D)) * ∑ j, v i j * (if z j then 1 else 0)

/-- The [total interference weight](goal) `∑ᵢ ∑ⱼ vᵢⱼ` of [weights](hyp:v). -/
def totW (v : U → U → ℝ) : ℝ := ∑ i, ∑ j, v i j

/-- The [within-cluster interference weight](goal) `∑ᵢ ∑ⱼ vᵢⱼ 1{c(i) = c(j)}` of
[weights](hyp:v) under [a clustering](hyp:clus). -/
def inW (v : U → U → ℝ) (clus : U → C) : ℝ := ∑ i, ∑ j, if clus j = clus i then v i j else 0

/-- Jiang & Wang's [weight `ρ`](goal) (Lemma 2, eq. (5)): the total weight over the
within-cluster weight of [weights](hyp:v) under [a clustering](hyp:clus). -/
noncomputable def jwRho (v : U → U → ℝ) (clus : U → C) : ℝ := totW v / inW v clus

section Moments

variable (q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)

/-- Shorthand for the mixed design at strict probabilities. -/
local notation "𝔇" => mixedDesign (C := C) (U := U) q p hq0.le hq1.le hp0.le hp1.le

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
lemma armSite_ne_coinSite (c c' : C) : (armSite c : Site C U) ≠ coinSite c' := by
  simp [armSite, coinSite]

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
lemma armSite_ne_unitSite (c : C) (i : U) : (armSite c : Site C U) ≠ unitSite i := by
  simp [armSite, unitSite]

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
lemma coinSite_ne_unitSite (c : C) (i : U) : (coinSite c : Site C U) ≠ unitSite i := by
  simp [coinSite, unitSite]

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
lemma zInd_of_arm (clus : U → C) (i : U) (ω : Site C U → Bool)
    (h : ω (armSite (clus i)) = true) : zInd clus i ω = treatInd (coinSite (clus i)) ω := by
  simp [zInd, assign, h, treatInd]

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
lemma zInd_of_not_arm (clus : U → C) (i : U) (ω : Site C U → Bool)
    (h : ω (armSite (clus i)) = false) : zInd clus i ω = treatInd (unitSite i) ω := by
  simp [zInd, assign, h, treatInd]

/-- One site: `E[g(ω s)] = π_s g(true) + (1 − π_s) g(false)`. -/
lemma E_one (s : Site C U) (g : Bool → ℝ) :
    (𝔇).E (fun ω => g (ω s)) = siteProb q p s * g true + (1 - siteProb q p s) * g false := by
  unfold mixedDesign
  exact bernoulliDesign_E_treatInd _ _ _ s g

/-- Statistics of disjoint blocks of sites factor. -/
lemma E_mul_block (S T : Finset (Site C U)) (hST : Disjoint S T)
    (f g : (Site C U → Bool) → ℝ) (hf : DependsOnBlock S f) (hg : DependsOnBlock T g) :
    (𝔇).E (fun ω => f ω * g ω) = (𝔇).E f * (𝔇).E g := by
  unfold mixedDesign bernoulliDesign
  refine FiniteDesign.E_prod_block_mul _ S f g hf (fun w w' h => hg w w' (fun s hs => ?_))
  exact h s (fun hsS => Finset.disjoint_left.mp hST hsS hs)

/-- Statistics of disjoint blocks of sites are uncorrelated. -/
lemma Cov_block (S T : Finset (Site C U)) (hST : Disjoint S T)
    (f g : (Site C U → Bool) → ℝ) (hf : DependsOnBlock S f) (hg : DependsOnBlock T g) :
    (𝔇).Cov f g = 0 := by
  unfold mixedDesign bernoulliDesign
  exact FiniteDesign.Cov_prod_disjoint_zero _ S T hST f g hf hg

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
lemma dependsOn_site (s : Site C U) (g : Bool → ℝ) :
    DependsOnBlock {s} (fun ω : Site C U → Bool => g (ω s)) := by
  intro ω ω' h
  show g (ω s) = g (ω' s)
  rw [h s (Finset.mem_singleton_self s)]

/-- Two distinct sites factor. -/
lemma E_two {s t : Site C U} (hst : s ≠ t) (f g : Bool → ℝ) :
    (𝔇).E (fun ω => f (ω s) * g (ω t))
      = (siteProb q p s * f true + (1 - siteProb q p s) * f false) *
        (siteProb q p t * g true + (1 - siteProb q p t) * g false) := by
  rw [E_mul_block q p hq0 hq1 hp0 hp1 {s} {t} (by simpa using hst) _ _ (dependsOn_site s f)
    (dependsOn_site t g), E_one q p hq0 hq1 hp0 hp1, E_one q p hq0 hq1 hp0 hp1]

omit [Fintype U] [Fintype C] in
/-- The treatment indicator depends only on the unit's arm flag, cluster coin and own coin. -/
lemma zInd_dependsOn (clus : U → C) (j : U) :
    DependsOnBlock {armSite (clus j), coinSite (clus j), unitSite j} (zInd clus j) := by
  intro ω ω' h
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
  have e : assign clus ω j = assign clus ω' j := by simp only [assign, h.1, h.2.1, h.2.2]
  unfold zInd
  rw [e]

lemma htw_one : htw p 1 = 1 / p := by unfold htw; ring

lemma htw_zero : htw p 0 = -(1 / (1 - p)) := by unfold htw; ring

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- The Horvitz–Thompson weight has mean zero under a `p`-coin. -/
lemma coin_mean_htw (hp0 : 0 < p) (hp1 : p < 1) :
    p * htw p 1 + (1 - p) * htw p 0 = 0 := by
  have : 1 - p ≠ 0 := by linarith
  rw [htw_one, htw_zero]; field_simp; ring

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- `E[t z] = 1` under a `p`-coin. -/
lemma coin_mean_htw_mul (hp0 : 0 < p) :
    p * (htw p 1 * 1) + (1 - p) * (htw p 0 * 0) = 1 := by
  have : p ≠ 0 := hp0.ne'
  rw [htw_one]; field_simp; ring

/-- Indicator of a Boolean, as a function to feed the one- and two-site lemmas. -/
abbrev bi : Bool → ℝ := fun b => if b then 1 else 0

/-- Indicator of `false`. -/
abbrev nbi : Bool → ℝ := fun b => if b then 0 else 1

/-- `E[zⱼ] = p`. -/
lemma E_zInd (clus : U → C) (j : U) : (𝔇).E (zInd clus j) = p := by
  have h : ∀ ω, zInd clus j ω =
      bi (ω (armSite (clus j))) * bi (ω (coinSite (clus j))) +
      (fun b => if b then (0 : ℝ) else 1) (ω (armSite (clus j))) * bi (ω (unitSite j)) := by
    intro ω
    by_cases ha : ω (armSite (clus j)) = true
    · rw [zInd_of_arm clus j ω ha]; simp [bi, ha, treatInd]
    · rw [Bool.not_eq_true] at ha
      rw [zInd_of_not_arm clus j ω ha]; simp [bi, ha, treatInd]
  rw [(𝔇).E_congr h, FiniteDesign.E_add,
    E_two q p hq0 hq1 hp0 hp1 (armSite_ne_coinSite _ _) bi bi,
    E_two q p hq0 hq1 hp0 hp1 (armSite_ne_unitSite _ _) (fun b => if b then (0 : ℝ) else 1) bi]
  simp [siteProb, armSite, coinSite, unitSite, bi]
  ring

/-! Cluster-arm moments. -/

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
/-- `w̃ᵢ F(zᵢ, zⱼ)` for `j` in `i`'s cluster is a function of the cluster's arm flag and
coin. -/
lemma armInd_mul_same (clus : U → C) {i j : U} (hij : clus j = clus i) (F : ℝ → ℝ → ℝ)
    (ω : Site C U → Bool) :
    armInd clus i ω * F (zInd clus i ω) (zInd clus j ω)
      = bi (ω (armSite (clus i))) * (fun b => F (bi b) (bi b)) (ω (coinSite (clus i))) := by
  by_cases ha : ω (armSite (clus i)) = true
  · have ha' : ω (armSite (clus j)) = true := by rw [hij]; exact ha
    rw [zInd_of_arm clus i ω ha, zInd_of_arm clus j ω ha', hij]
    simp [armInd, bi, ha, treatInd]
  · simp [armInd, bi, treatInd, ha]

omit [Fintype U] [Fintype C] in
lemma armInd_htw_dependsOn (clus : U → C) (i : U) (F : ℝ → ℝ) :
    DependsOnBlock {armSite (clus i), coinSite (clus i)}
      (fun ω => armInd clus i ω * F (zInd clus i ω)) := by
  intro ω ω' h
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
  have e : ∀ ω, armInd clus i ω * F (zInd clus i ω)
      = bi (ω (armSite (clus i))) * (fun b => F (bi b)) (ω (coinSite (clus i))) :=
    fun ω => armInd_mul_same clus (i := i) (j := i) rfl (fun x _ => F x) ω
  simp only
  rw [e ω, e ω', h.1, h.2]

omit [Fintype U] [Fintype C] in
lemma disjoint_cluster_blocks (clus : U → C) {i j : U} (hij : clus j ≠ clus i) :
    Disjoint ({armSite (clus i), coinSite (clus i)} : Finset (Site C U))
      {armSite (clus j), coinSite (clus j), unitSite j} := by
  simp [Finset.disjoint_left, armSite, coinSite, unitSite, Ne.symm hij]

/-- `E[w̃ᵢ F(zᵢ, zⱼ)]` for `j` in `i`'s cluster: `q (p F(1,1) + (1−p) F(0,0))`. -/
lemma E_arm_same (clus : U → C) {i j : U} (hij : clus j = clus i) (F : ℝ → ℝ → ℝ) :
    (𝔇).E (fun ω => armInd clus i ω * F (zInd clus i ω) (zInd clus j ω))
      = q * (p * F 1 1 + (1 - p) * F 0 0) := by
  rw [(𝔇).E_congr (armInd_mul_same clus hij F),
    E_two q p hq0 hq1 hp0 hp1 (armSite_ne_coinSite _ _) bi (fun b => F (bi b) (bi b))]
  simp [siteProb, armSite, coinSite, bi]

/-- `E[w̃ᵢ (zᵢ/p − (1−zᵢ)/(1−p))] = 0`. -/
lemma E_arm_htw (clus : U → C) (i : U) :
    (𝔇).E (fun ω => armInd clus i ω * htw p (zInd clus i ω)) = 0 := by
  rw [E_arm_same q p hq0 hq1 hp0 hp1 clus (i := i) (j := i) rfl (fun x _ => htw p x),
    coin_mean_htw p hp0 hp1, mul_zero]

/-- `E[w̃ᵢ tᵢ zⱼ] = q 1{c(i) = c(j)}` (any `j`, including `j = i`). -/
lemma E_arm_htw_z (clus : U → C) (i j : U) :
    (𝔇).E (fun ω => armInd clus i ω * htw p (zInd clus i ω) * zInd clus j ω)
      = if clus j = clus i then q else 0 := by
  split_ifs with hij
  · rw [(𝔇).E_congr (fun ω => mul_assoc _ _ _),
      E_arm_same q p hq0 hq1 hp0 hp1 clus hij (fun x y => htw p x * y),
      coin_mean_htw_mul p hp0, mul_one]
  · rw [E_mul_block q p hq0 hq1 hp0 hp1 _ _ (disjoint_cluster_blocks clus hij) _ _
      (armInd_htw_dependsOn clus i (htw p)) (zInd_dependsOn clus j),
      E_arm_htw q p hq0 hq1 hp0 hp1, zero_mul]

/-- `E[w̃ᵢ tᵢ zᵢ zⱼ] = q` within a cluster and `qp` across clusters. -/
lemma E_arm_htw_zz (clus : U → C) (i j : U) :
    (𝔇).E (fun ω => armInd clus i ω * htw p (zInd clus i ω) * (zInd clus i ω * zInd clus j ω))
      = if clus j = clus i then q else q * p := by
  have hq : (𝔇).E (fun ω => armInd clus i ω * (htw p (zInd clus i ω) * zInd clus i ω)) = q := by
    rw [E_arm_same q p hq0 hq1 hp0 hp1 clus (i := i) (j := i) rfl (fun x _ => htw p x * x)]
    have := coin_mean_htw_mul p hp0
    simp only [mul_one, mul_zero] at this ⊢
    rw [this, mul_one]
  split_ifs with hij
  · rw [(𝔇).E_congr (fun ω => mul_assoc _ _ _),
      E_arm_same q p hq0 hq1 hp0 hp1 clus hij (fun x y => htw p x * (x * y))]
    have := coin_mean_htw_mul p hp0
    simp only [mul_one, mul_zero] at this ⊢
    rw [this, mul_one]
  · rw [(𝔇).E_congr (fun ω => show _ = (armInd clus i ω * (htw p (zInd clus i ω) *
        zInd clus i ω)) * zInd clus j ω by ring),
      E_mul_block q p hq0 hq1 hp0 hp1 _ _ (disjoint_cluster_blocks clus hij) _ _
        (armInd_htw_dependsOn clus i (fun x => htw p x * x)) (zInd_dependsOn clus j),
      E_zInd q p hq0 hq1 hp0 hp1, hq]

/-! Bernoulli-arm moments. -/

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
/-- `(1 − w̃ᵢ) F(zᵢ)` is a function of the arm flag and the unit's own coin. -/
lemma bern_mul (clus : U → C) (i : U) (F : ℝ → ℝ) (ω : Site C U → Bool) :
    (1 - armInd clus i ω) * F (zInd clus i ω)
      = (fun b => if b then (0 : ℝ) else 1) (ω (armSite (clus i))) *
        (fun b => F (bi b)) (ω (unitSite i)) := by
  by_cases ha : ω (armSite (clus i)) = true
  · simp [armInd, treatInd, ha]
  · rw [Bool.not_eq_true] at ha
    rw [zInd_of_not_arm clus i ω ha]
    simp [armInd, treatInd, ha, bi]

omit [Fintype U] [Fintype C] in
lemma bern_dependsOn (clus : U → C) (i : U) (F : ℝ → ℝ) :
    DependsOnBlock {armSite (clus i), unitSite i}
      (fun ω => (1 - armInd clus i ω) * F (zInd clus i ω)) := by
  intro ω ω' h
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
  simp only
  rw [bern_mul, bern_mul, h.1, h.2]

lemma E_bern (clus : U → C) (i : U) (F : ℝ → ℝ) :
    (𝔇).E (fun ω => (1 - armInd clus i ω) * F (zInd clus i ω))
      = (1 - q) * (p * F 1 + (1 - p) * F 0) := by
  rw [(𝔇).E_congr (bern_mul clus i F), E_two q p hq0 hq1 hp0 hp1 (armSite_ne_unitSite _ _)
    (fun b => if b then (0 : ℝ) else 1) (fun b => F (bi b))]
  simp [siteProb, armSite, unitSite, bi]

/-- For `j ≠ i`: `E[(1 − w̃ᵢ) F(zᵢ) zⱼ] = (1 − q)(p F(1) + (1−p) F(0)) p`. -/
lemma E_bern_z (clus : U → C) {i j : U} (hij : j ≠ i) (F : ℝ → ℝ) :
    (𝔇).E (fun ω => (1 - armInd clus i ω) * F (zInd clus i ω) * zInd clus j ω)
      = (1 - q) * (p * F 1 + (1 - p) * F 0) * p := by
  by_cases hc : clus j = clus i
  · -- Same cluster: on the Bernoulli arm `zⱼ` is `j`'s own coin.
    have hpt : ∀ ω, (1 - armInd clus i ω) * F (zInd clus i ω) * zInd clus j ω
        = (1 - armInd clus i ω) * F (zInd clus i ω) * bi (ω (unitSite j)) := by
      intro ω
      by_cases ha : ω (armSite (clus i)) = true
      · simp [armInd, treatInd, ha]
      · rw [Bool.not_eq_true] at ha
        have ha' : ω (armSite (clus j)) = false := by rw [hc]; exact ha
        rw [zInd_of_not_arm clus j ω ha']
        simp [treatInd, bi]
    have hdisj : Disjoint ({armSite (clus i), unitSite i} : Finset (Site C U)) {unitSite j} := by
      simp [Finset.disjoint_left, armSite, unitSite, Ne.symm hij]
    rw [(𝔇).E_congr hpt, E_mul_block q p hq0 hq1 hp0 hp1 _ _ hdisj _ _
      (bern_dependsOn clus i F) (dependsOn_site (unitSite j) bi), E_bern q p hq0 hq1 hp0 hp1,
      E_one q p hq0 hq1 hp0 hp1]
    simp [siteProb, unitSite, bi]
  · have hdisj : Disjoint ({armSite (clus i), unitSite i} : Finset (Site C U))
        {armSite (clus j), coinSite (clus j), unitSite j} := by
      simp [Finset.disjoint_left, armSite, coinSite, unitSite, Ne.symm hc, Ne.symm hij]
    rw [E_mul_block q p hq0 hq1 hp0 hp1 _ _ hdisj _ _ (bern_dependsOn clus i F)
      (zInd_dependsOn clus j), E_bern q p hq0 hq1 hp0 hp1, E_zInd q p hq0 hq1 hp0 hp1]

/-! Expectations of the arm estimators under the weighted linear model. -/

omit [Fintype C] [DecidableEq U] [DecidableEq C] in
/-- Pointwise expansion of one unit's term under the weighted linear model. -/
lemma term_wlin (v : U → U → ℝ) (α β : U → ℝ) (φ₁ φ₀ : ℝ) (clus : U → C) (i : U)
    (a : ℝ) (ω : Site C U → Bool) :
    a * htw p (zInd clus i ω) * wlinOutcome v α β φ₁ φ₀ i (assign clus ω)
      = α i * (a * htw p (zInd clus i ω)) + β i * (a * htw p (zInd clus i ω) * zInd clus i ω)
        + ∑ j, v i j * (φ₀ * (a * htw p (zInd clus i ω) * zInd clus j ω)
          + (φ₁ - φ₀) * (a * htw p (zInd clus i ω) * (zInd clus i ω * zInd clus j ω))) := by
  have hz : ∀ k, (if assign clus ω k then (1 : ℝ) else 0) = zInd clus k ω := fun _ => rfl
  simp only [wlinOutcome, hz]
  rw [Finset.mul_sum]
  have : ∀ j, (φ₁ * zInd clus i ω + φ₀ * (1 - zInd clus i ω)) * (v i j * zInd clus j ω)
      = v i j * (φ₀ * zInd clus j ω + (φ₁ - φ₀) * (zInd clus i ω * zInd clus j ω)) :=
    fun j => by ring
  simp only [this]
  rw [mul_add, mul_add, Finset.mul_sum]
  simp only [add_assoc]
  congr 1
  · ring
  congr 1
  · ring
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Expectation of the cluster-arm estimator** under the weighted linear model:
`E[τ̂_c] = (1/n) ∑ᵢ [βᵢ + ∑ⱼ vᵢⱼ (φ₁ if c(j) = c(i), else (φ₁ − φ₀) p)]`. -/
theorem E_tauC_wlin (v : U → U → ℝ) (α β : U → ℝ) (φ₁ φ₀ : ℝ) (clus : U → C) :
    (𝔇).E (tauC q p clus (wlinOutcome v α β φ₁ φ₀))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, (β i +
          ∑ j, v i j * (if clus j = clus i then φ₁ else (φ₁ - φ₀) * p)) := by
  unfold tauC
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  have hi : ∀ i, (𝔇).E (fun ω => armInd clus i ω * htw p (zInd clus i ω) *
      wlinOutcome v α β φ₁ φ₀ i (assign clus ω))
      = q * (β i + ∑ j, v i j * (if clus j = clus i then φ₁ else (φ₁ - φ₀) * p)) := by
    intro i
    rw [(𝔇).E_congr (fun ω => term_wlin p v α β φ₁ φ₀ clus i (armInd clus i ω) ω)]
    simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_sum,
      E_arm_htw q p hq0 hq1 hp0 hp1, E_arm_htw_z q p hq0 hq1 hp0 hp1,
      E_arm_htw_zz q p hq0 hq1 hp0 hp1, if_true]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp only [hi]
  rw [← Finset.mul_sum]
  have hq : q ≠ 0 := hq0.ne'
  field_simp

/-- **Expectation of the Bernoulli-arm estimator** under the weighted linear model with
[no self-weights](hyp:hv): `E[τ̂_b] = β̄ + (φ₁ − φ₀) p ∑ᵢⱼ vᵢⱼ / n`. -/
theorem E_tauB_wlin (v : U → U → ℝ) (hv : ∀ i, v i i = 0) (α β : U → ℝ) (φ₁ φ₀ : ℝ)
    (clus : U → C) :
    (𝔇).E (tauB q p clus (wlinOutcome v α β φ₁ φ₀))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, (β i + (φ₁ - φ₀) * p * ∑ j, v i j) := by
  unfold tauB
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  have hi : ∀ i, (𝔇).E (fun ω => (1 - armInd clus i ω) * htw p (zInd clus i ω) *
      wlinOutcome v α β φ₁ φ₀ i (assign clus ω))
      = (1 - q) * (β i + (φ₁ - φ₀) * p * ∑ j, v i j) := by
    intro i
    rw [(𝔇).E_congr (fun ω => term_wlin p v α β φ₁ φ₀ clus i (1 - armInd clus i ω) ω)]
    simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    have h0 := E_bern q p hq0 hq1 hp0 hp1 clus i (htw p)
    have h1 := E_bern q p hq0 hq1 hp0 hp1 clus i (fun x => htw p x * x)
    rw [(𝔇).E_congr (fun ω => show (1 - armInd clus i ω) * htw p (zInd clus i ω) *
        zInd clus i ω = (1 - armInd clus i ω) * (htw p (zInd clus i ω) * zInd clus i ω) by
        ring), h0, h1, coin_mean_htw p hp0 hp1, coin_mean_htw_mul p hp0]
    have hj : ∀ j, v i j * (φ₀ * (𝔇).E (fun ω => (1 - armInd clus i ω) * htw p (zInd clus i ω)
          * zInd clus j ω) + (φ₁ - φ₀) * (𝔇).E (fun ω => (1 - armInd clus i ω) *
          htw p (zInd clus i ω) * (zInd clus i ω * zInd clus j ω)))
        = v i j * ((φ₁ - φ₀) * (1 - q) * p) := by
      intro j
      by_cases hji : j = i
      · subst hji; rw [hv]; ring
      rw [E_bern_z q p hq0 hq1 hp0 hp1 clus hji (htw p), coin_mean_htw p hp0 hp1,
        (𝔇).E_congr (fun ω => show (1 - armInd clus i ω) * htw p (zInd clus i ω) *
          (zInd clus i ω * zInd clus j ω) = (1 - armInd clus i ω) *
          (htw p (zInd clus i ω) * zInd clus i ω) * zInd clus j ω by ring),
        E_bern_z q p hq0 hq1 hp0 hp1 clus hji (fun x => htw p x * x),
        coin_mean_htw_mul p hp0]
      ring
    simp only [hj]
    rw [← Finset.sum_mul]
    ring
  simp only [hi]
  rw [← Finset.mul_sum]
  have hq : 1 - q ≠ 0 := by linarith
  field_simp

omit [DecidableEq U] in
/-- The [total effect](goal) (Jiang & Wang's TTE, the GATE) of the weighted linear model:
`β̄ + φ₁ ∑ᵢⱼ vᵢⱼ / n`. -/
theorem gate_wlin (v : U → U → ℝ) (α β : U → ℝ) (φ₁ φ₀ : ℝ) :
    gate (wlinOutcome v α β φ₁ φ₀)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, (β i + φ₁ * ∑ j, v i j) := by
  unfold gate
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [wlinOutcome]
  ring

/-! ### Variance without interference

Without interference the cluster-arm estimator is a sum of per-cluster functions of the
cluster's arm flag and coin, and the Bernoulli-arm estimator a sum of per-cluster functions
of the arm flag and the cluster's unit coins. Clusters are independent, so both variances
are sums over clusters. The arms are *not* independent: a cluster is in exactly one of them,
which gives the covariance `−∑ₖ τₖ²/n²`. -/

/-- The variance of `ρX + (1 − ρ)Y`. -/
lemma var_tauM (clus : U → C) (μ : U → (U → Bool) → ℝ) (ρ : ℝ) :
    (𝔇).Var (tauM q p ρ clus μ)
      = ρ ^ 2 * (𝔇).Var (tauC q p clus μ) + (1 - ρ) ^ 2 * (𝔇).Var (tauB q p clus μ)
        + 2 * ρ * (1 - ρ) * (𝔇).Cov (tauC q p clus μ) (tauB q p clus μ) := by
  rw [(𝔇).Var_congr (fun ω => show tauM q p ρ clus μ ω
      = ρ * tauC q p clus μ ω - (-(1 - ρ)) * tauB q p clus μ ω by unfold tauM; ring),
    FiniteDesign.Var_sub, FiniteDesign.Var_const_mul, FiniteDesign.Var_const_mul,
    FiniteDesign.Cov_const_mul_left, FiniteDesign.Cov_const_mul_right]
  ring

/-- The unit-level Horvitz–Thompson value of a two-valued outcome. -/
noncomputable def coinTerm (p a b : ℝ) (x : Bool) : ℝ := if x then a / p else -(b / (1 - p))

/-- The per-cluster Horvitz–Thompson value of the cluster arm without interference. -/
noncomputable def clusterArmTerm (p : ℝ) (clus : U → C) (y1 y0 : U → ℝ) (c : C)
    (ω : Site C U → Bool) : ℝ :=
  bi (ω (armSite c)) * coinTerm p (clusterTotal clus y1 c) (clusterTotal clus y0 c)
    (ω (coinSite c))

/-- The within-cluster unit sum of the Bernoulli arm without interference. -/
noncomputable def bernSum (p : ℝ) (clus : U → C) (y1 y0 : U → ℝ) (c : C)
    (ω : Site C U → Bool) : ℝ :=
  ∑ i ∈ univ.filter (fun i => clus i = c), coinTerm p (y1 i) (y0 i) (ω (unitSite i))

/-- The per-cluster Horvitz–Thompson value of the Bernoulli arm without interference. -/
noncomputable def bernArmTerm (p : ℝ) (clus : U → C) (y1 y0 : U → ℝ) (c : C)
    (ω : Site C U → Bool) : ℝ :=
  nbi (ω (armSite c)) * bernSum p clus y1 y0 c ω

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
lemma armTerm_noInt (clus : U → C) (y1 y0 : U → ℝ) (i : U) (ω : Site C U → Bool) :
    armInd clus i ω * htw p (zInd clus i ω) * noInterference y1 y0 i (assign clus ω)
      = bi (ω (armSite (clus i))) * coinTerm p (y1 i) (y0 i) (ω (coinSite (clus i))) := by
  by_cases ha : ω (armSite (clus i)) = true
  · have hz := zInd_of_arm clus i ω ha
    have hs : assign clus ω i = ω (coinSite (clus i)) := by simp [assign, ha]
    by_cases hc : ω (coinSite (clus i)) = true
    · simp [armInd, treatInd, ha, hz, noInterference, hs, hc, htw, coinTerm, bi]; ring
    · rw [Bool.not_eq_true] at hc
      simp [armInd, treatInd, ha, hz, noInterference, hs, hc, htw, coinTerm, bi]; ring
  · simp [armInd, treatInd, ha, bi]

omit [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] in
lemma bernTerm_noInt (clus : U → C) (y1 y0 : U → ℝ) (i : U) (ω : Site C U → Bool) :
    (1 - armInd clus i ω) * htw p (zInd clus i ω) * noInterference y1 y0 i (assign clus ω)
      = nbi (ω (armSite (clus i))) * coinTerm p (y1 i) (y0 i) (ω (unitSite i)) := by
  by_cases ha : ω (armSite (clus i)) = true
  · simp [armInd, treatInd, ha, nbi]
  · rw [Bool.not_eq_true] at ha
    have hz := zInd_of_not_arm clus i ω ha
    have hs : assign clus ω i = ω (unitSite i) := by simp [assign, ha]
    by_cases hc : ω (unitSite i) = true
    · simp [armInd, treatInd, ha, hz, noInterference, hs, hc, htw, coinTerm, nbi]; ring
    · rw [Bool.not_eq_true] at hc
      simp [armInd, treatInd, ha, hz, noInterference, hs, hc, htw, coinTerm, nbi]; ring

omit [DecidableEq U] in
lemma tauC_noInt_eq (clus : U → C) (y1 y0 : U → ℝ) (ω : Site C U → Bool) :
    tauC q p clus (noInterference y1 y0) ω
      = ∑ c, (1 / ((Fintype.card U : ℝ) * q)) * clusterArmTerm p clus y1 y0 c ω := by
  unfold tauC
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise univ clus]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ∀ i ∈ univ.filter (fun i => clus i = c),
      armInd clus i ω * htw p (zInd clus i ω) * noInterference y1 y0 i (assign clus ω)
        = bi (ω (armSite c)) * coinTerm p (y1 i) (y0 i) (ω (coinSite c)) := by
    intro i hi
    rw [armTerm_noInt, (Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  unfold clusterArmTerm clusterTotal coinTerm
  congr 1
  split_ifs
  · rw [Finset.sum_div]
  · rw [Finset.sum_div, Finset.sum_neg_distrib]

omit [DecidableEq U] in
lemma tauB_noInt_eq (clus : U → C) (y1 y0 : U → ℝ) (ω : Site C U → Bool) :
    tauB q p clus (noInterference y1 y0) ω
      = ∑ c, (1 / ((Fintype.card U : ℝ) * (1 - q))) * bernArmTerm p clus y1 y0 c ω := by
  unfold tauB
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise univ clus]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ∀ i ∈ univ.filter (fun i => clus i = c),
      (1 - armInd clus i ω) * htw p (zInd clus i ω) * noInterference y1 y0 i (assign clus ω)
        = nbi (ω (armSite c)) * coinTerm p (y1 i) (y0 i) (ω (unitSite i)) := by
    intro i hi
    rw [bernTerm_noInt, (Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  rfl

omit [Fintype C] in
lemma clusterArmTerm_dependsOn (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    DependsOnBlock {armSite c, coinSite c} (clusterArmTerm p clus y1 y0 c) := by
  intro ω ω' h
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
  unfold clusterArmTerm
  rw [h.1, h.2]

/-- The sites of cluster `c`'s Bernoulli-arm term: its arm flag and its units' coins. -/
def bernBlock (clus : U → C) (c : C) : Finset (Site C U) :=
  insert (armSite c) ((univ.filter (fun i => clus i = c)).image unitSite)

omit [Fintype C] in
lemma bernSum_dependsOn (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    DependsOnBlock ((univ.filter (fun i => clus i = c)).image unitSite)
      (bernSum p clus y1 y0 c) := by
  intro ω ω' h
  unfold bernSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h (unitSite i) (Finset.mem_image_of_mem _ hi)]

omit [Fintype C] in
lemma bernArmTerm_dependsOn (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    DependsOnBlock (bernBlock clus c) (bernArmTerm p clus y1 y0 c) := by
  intro ω ω' h
  unfold bernArmTerm
  rw [h (armSite c) (Finset.mem_insert_self _ _),
    bernSum_dependsOn p clus y1 y0 c ω ω' (fun s hs => h s (Finset.mem_insert_of_mem hs))]

omit [Fintype U] [Fintype C] in
lemma disjoint_arm_blocks {c c' : C} (h : c ≠ c') :
    Disjoint ({armSite c, coinSite c} : Finset (Site C U)) {armSite c', coinSite c'} := by
  simp [Finset.disjoint_left, armSite, coinSite, h]

omit [Fintype C] in
lemma disjoint_arm_bernBlock (clus : U → C) {c c' : C} (h : c ≠ c') :
    Disjoint ({armSite c, coinSite c} : Finset (Site C U)) (bernBlock clus c') := by
  simp [Finset.disjoint_left, bernBlock, armSite, coinSite, unitSite, h]

omit [Fintype C] in
lemma disjoint_bernBlocks (clus : U → C) {c c' : C} (h : c ≠ c') :
    Disjoint (bernBlock clus c) (bernBlock clus c') := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  simp only [bernBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hs hs'
  rcases hs with rfl | ⟨i, hi, rfl⟩ <;> rcases hs' with h' | ⟨i', hi', h'⟩
  · exact h (by simpa [armSite] using h')
  · simp [armSite, unitSite] at h'
  · simp [armSite, unitSite] at h'
  · simp only [unitSite, Sum.inr.injEq] at h'
    exact h (hi ▸ hi' ▸ congrArg clus h'.symm)

omit [Fintype C] in
lemma disjoint_arm_units (clus : U → C) (c : C) :
    Disjoint ({armSite c} : Finset (Site C U))
      ((univ.filter (fun i => clus i = c)).image unitSite) := by
  simp [armSite, unitSite]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma coinTerm_mean (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    p * coinTerm p a b true + (1 - p) * coinTerm p a b false = a - b := by
  have : 1 - p ≠ 0 := by linarith
  have : p ≠ 0 := hp0.ne'
  simp only [coinTerm, if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma coinTerm_sq_mean (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    p * coinTerm p a b true ^ 2 + (1 - p) * coinTerm p a b false ^ 2
      = p * (1 - p) * (a / p + b / (1 - p)) ^ 2 + (a - b) ^ 2 := by
  have : 1 - p ≠ 0 := by linarith
  have : p ≠ 0 := hp0.ne'
  simp only [coinTerm, if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

lemma E_clusterArmTerm (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    (𝔇).E (clusterArmTerm p clus y1 y0 c)
      = q * (clusterTotal clus y1 c - clusterTotal clus y0 c) := by
  unfold clusterArmTerm
  rw [E_two q p hq0 hq1 hp0 hp1 (armSite_ne_coinSite _ _) bi
    (coinTerm p (clusterTotal clus y1 c) (clusterTotal clus y0 c))]
  simp only [siteProb, armSite, coinSite, Sum.elim_inl, Sum.elim_inr, bi, if_true,
    Bool.false_eq_true, if_false, mul_one, mul_zero, add_zero]
  rw [coinTerm_mean p hp0 hp1]

lemma var_clusterArmTerm (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    (𝔇).Var (clusterArmTerm p clus y1 y0 c)
      = q * (p * (1 - p) * (clusterTotal clus y1 c / p + clusterTotal clus y0 c / (1 - p)) ^ 2)
        + q * (1 - q) * (clusterTotal clus y1 c - clusterTotal clus y0 c) ^ 2 := by
  rw [FiniteDesign.Var_eq, E_clusterArmTerm q p hq0 hq1 hp0 hp1]
  unfold clusterArmTerm
  rw [(𝔇).E_congr (fun ω => show (bi (ω (armSite c)) * coinTerm p (clusterTotal clus y1 c)
      (clusterTotal clus y0 c) (ω (coinSite c))) ^ 2 = (fun b => bi b ^ 2) (ω (armSite c)) *
      (fun b => coinTerm p (clusterTotal clus y1 c) (clusterTotal clus y0 c) b ^ 2)
        (ω (coinSite c)) by ring),
    E_two q p hq0 hq1 hp0 hp1 (armSite_ne_coinSite _ _) (fun b => bi b ^ 2)
      (fun b => coinTerm p (clusterTotal clus y1 c) (clusterTotal clus y0 c) b ^ 2)]
  simp only [siteProb, armSite, coinSite, Sum.elim_inl, Sum.elim_inr, bi, if_true,
    Bool.false_eq_true, if_false]
  rw [coinTerm_sq_mean p hp0 hp1]
  ring

lemma E_bernSum (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    (𝔇).E (bernSum p clus y1 y0 c) = clusterTotal clus y1 c - clusterTotal clus y0 c := by
  unfold bernSum clusterTotal
  rw [FiniteDesign.E_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E_one q p hq0 hq1 hp0 hp1 (unitSite i) (coinTerm p (y1 i) (y0 i))]
  simp only [siteProb, unitSite, Sum.elim_inr]
  exact coinTerm_mean p hp0 hp1 _ _

lemma var_bernSum (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    (𝔇).Var (bernSum p clus y1 y0 c)
      = ∑ i ∈ univ.filter (fun i => clus i = c),
          p * (1 - p) * (y1 i / p + y0 i / (1 - p)) ^ 2 := by
  unfold bernSum
  have h := (𝔇).Var_linear_comb (univ.filter (fun i => clus i = c)) (fun _ => 1)
    (fun i ω => coinTerm p (y1 i) (y0 i) (ω (unitSite i)))
  simp only [one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · rw [FiniteDesign.Cov_self, FiniteDesign.Var_eq,
      E_one q p hq0 hq1 hp0 hp1 (unitSite i) (fun x => coinTerm p (y1 i) (y0 i) x ^ 2),
      E_one q p hq0 hq1 hp0 hp1 (unitSite i) (coinTerm p (y1 i) (y0 i))]
    simp only [siteProb, unitSite, Sum.elim_inr]
    rw [coinTerm_sq_mean p hp0 hp1, coinTerm_mean p hp0 hp1]
    ring
  · intro j _ hji
    have hd : Disjoint ({unitSite i} : Finset (Site C U)) {unitSite j} := by
      simp [unitSite, Ne.symm hji]
    exact Cov_block q p hq0 hq1 hp0 hp1 _ _ hd _ _
      (dependsOn_site (unitSite i) (coinTerm p (y1 i) (y0 i)))
      (dependsOn_site (unitSite j) (coinTerm p (y1 j) (y0 j)))
  · intro h; exact absurd hi h

lemma E_bernArmTerm (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    (𝔇).E (bernArmTerm p clus y1 y0 c)
      = (1 - q) * (clusterTotal clus y1 c - clusterTotal clus y0 c) := by
  unfold bernArmTerm
  have h := E_mul_block q p hq0 hq1 hp0 hp1 _ _ (disjoint_arm_units clus c)
    (fun ω => nbi (ω (armSite c))) (bernSum p clus y1 y0 c)
    (dependsOn_site (armSite c) nbi) (bernSum_dependsOn p clus y1 y0 c)
  rw [h, E_one q p hq0 hq1 hp0 hp1 (armSite c) nbi, E_bernSum q p hq0 hq1 hp0 hp1]
  simp [siteProb, armSite, nbi]

lemma var_bernArmTerm (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    (𝔇).Var (bernArmTerm p clus y1 y0 c)
      = (1 - q) * ∑ i ∈ univ.filter (fun i => clus i = c),
          p * (1 - p) * (y1 i / p + y0 i / (1 - p)) ^ 2
        + q * (1 - q) * (clusterTotal clus y1 c - clusterTotal clus y0 c) ^ 2 := by
  rw [FiniteDesign.Var_eq, E_bernArmTerm q p hq0 hq1 hp0 hp1]
  have hdep2 : DependsOnBlock ((univ.filter (fun i => clus i = c)).image unitSite)
      (fun ω => bernSum p clus y1 y0 c ω ^ 2) := by
    intro ω ω' h
    simp only
    rw [bernSum_dependsOn p clus y1 y0 c ω ω' h]
  have h1 : ∀ ω, bernArmTerm p clus y1 y0 c ω ^ 2
      = (fun b => nbi b ^ 2) (ω (armSite c)) * bernSum p clus y1 y0 c ω ^ 2 := by
    intro ω; unfold bernArmTerm; ring
  have h2 := E_mul_block q p hq0 hq1 hp0 hp1 _ _ (disjoint_arm_units clus c)
    (fun ω => (fun b => nbi b ^ 2) (ω (armSite c))) (fun ω => bernSum p clus y1 y0 c ω ^ 2)
    (dependsOn_site (armSite c) (fun b => nbi b ^ 2)) hdep2
  have hA2 : (𝔇).E (fun ω => bernSum p clus y1 y0 c ω ^ 2)
      = (𝔇).Var (bernSum p clus y1 y0 c) + ((𝔇).E (bernSum p clus y1 y0 c)) ^ 2 := by
    rw [FiniteDesign.Var_eq]; ring
  rw [(𝔇).E_congr h1, h2, E_one q p hq0 hq1 hp0 hp1 (armSite c) (fun b => nbi b ^ 2), hA2,
    var_bernSum q p hq0 hq1 hp0 hp1, E_bernSum q p hq0 hq1 hp0 hp1]
  simp [siteProb, armSite, nbi]
  ring

/-- `E[X_c Y_c]`: a cluster is in only one arm, so the product of its two arm terms is zero. -/
lemma cov_arm_bern_same (clus : U → C) (y1 y0 : U → ℝ) (c : C) :
    (𝔇).Cov (clusterArmTerm p clus y1 y0 c) (bernArmTerm p clus y1 y0 c)
      = -(q * (1 - q) * (clusterTotal clus y1 c - clusterTotal clus y0 c) ^ 2) := by
  rw [FiniteDesign.Cov_eq, E_clusterArmTerm q p hq0 hq1 hp0 hp1,
    E_bernArmTerm q p hq0 hq1 hp0 hp1]
  have hz : ∀ ω, clusterArmTerm p clus y1 y0 c ω * bernArmTerm p clus y1 y0 c ω = 0 := by
    intro ω
    unfold clusterArmTerm bernArmTerm
    by_cases ha : ω (armSite c) = true <;> simp [bi, nbi, ha]
  rw [(𝔇).E_congr hz, FiniteDesign.E_const]
  ring

/-- Sum over clusters of block terms with no cross-cluster covariance. -/
lemma var_sum_blocks (X : C → (Site C U → Bool) → ℝ) (a : ℝ)
    (hX : ∀ c c', c ≠ c' → (𝔇).Cov (X c) (X c') = 0) :
    (𝔇).Var (fun ω => ∑ c, a * X c ω) = a ^ 2 * ∑ c, (𝔇).Var (X c) := by
  rw [(𝔇).Var_linear_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [hX c c' (Ne.symm hc'), mul_zero])
    (by simp), FiniteDesign.Cov_self]
  ring

/-- **Variance of the cluster-arm estimator without interference.** With `T_c(d)` the
total of cluster `c`'s potential outcomes `y_d`,
`Var τ̂_c = (1/q) (1/n)² ∑_c p(1−p)(T_c(1)/p + T_c(0)/(1−p))² + ((1−q)/q) (1/n)² ∑_c τ_c²`,
`τ_c = T_c(1) − T_c(0)`. The first term is `1/q` times the variance of the cluster-randomized
Horvitz–Thompson estimator on the whole population (`var_tauHat_noInterference`). -/
theorem var_tauC_noInt (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Var (tauC q p clus (noInterference y1 y0))
      = (1 / q) * ((1 / (Fintype.card U : ℝ)) ^ 2 * ∑ c, p * (1 - p) *
            (clusterTotal clus y1 c / p + clusterTotal clus y0 c / (1 - p)) ^ 2)
        + ((1 - q) / q) * ((1 / (Fintype.card U : ℝ)) ^ 2 *
            ∑ c, (clusterTotal clus y1 c - clusterTotal clus y0 c) ^ 2) := by
  rw [(𝔇).Var_congr (tauC_noInt_eq q p clus y1 y0),
    var_sum_blocks q p hq0 hq1 hp0 hp1 _ _ (fun c c' hc => Cov_block q p hq0 hq1 hp0 hp1 _ _
      (disjoint_arm_blocks hc) _ _ (clusterArmTerm_dependsOn p clus y1 y0 c)
      (clusterArmTerm_dependsOn p clus y1 y0 c'))]
  simp only [var_clusterArmTerm q p hq0 hq1 hp0 hp1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hq : q ≠ 0 := hq0.ne'
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · simp [hn]
  have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **Variance of the Bernoulli-arm estimator without interference.**
`Var τ̂_b = (1/(1−q)) (1/n)² ∑ᵢ p(1−p)(yᵢ(1)/p + yᵢ(0)/(1−p))² + (q/(1−q)) (1/n)² ∑_c τ_c²`.
The first term is `1/(1−q)` times the Bernoulli-design variance on the whole population. The
second does not shrink with `n` when clusters are large: the Bernoulli arm is drawn cluster by
cluster. -/
theorem var_tauB_noInt (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Var (tauB q p clus (noInterference y1 y0))
      = (1 / (1 - q)) * ((1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, p * (1 - p) *
            (y1 i / p + y0 i / (1 - p)) ^ 2)
        + (q / (1 - q)) * ((1 / (Fintype.card U : ℝ)) ^ 2 *
            ∑ c, (clusterTotal clus y1 c - clusterTotal clus y0 c) ^ 2) := by
  rw [(𝔇).Var_congr (tauB_noInt_eq q p clus y1 y0),
    var_sum_blocks q p hq0 hq1 hp0 hp1 _ _ (fun c c' hc => Cov_block q p hq0 hq1 hp0 hp1 _ _
      (disjoint_bernBlocks clus hc) _ _ (bernArmTerm_dependsOn p clus y1 y0 c)
      (bernArmTerm_dependsOn p clus y1 y0 c')),
    ← Finset.sum_fiberwise univ clus (fun i => p * (1 - p) * (y1 i / p + y0 i / (1 - p)) ^ 2)]
  have hq : 1 - q ≠ 0 := by linarith
  have key : ∀ S T : ℝ, (1 / ((Fintype.card U : ℝ) * (1 - q))) ^ 2 * ((1 - q) * S
      + q * (1 - q) * T) = 1 / (1 - q) * ((1 / (Fintype.card U : ℝ)) ^ 2 * S)
        + q / (1 - q) * ((1 / (Fintype.card U : ℝ)) ^ 2 * T) := by
    intro S T
    rcases eq_or_ne (Fintype.card U : ℝ) 0 with hn | hn
    · simp [hn]
    · field_simp
  simp only [var_bernArmTerm q p hq0 hq1 hp0 hp1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, key]

/-- **Covariance of the arm estimators without interference:** `−(1/n)² ∑_c τ_c²`. It is
zero only if every cluster's total effect is zero, so the arm estimators of Jiang & Wang's
design are not independent. -/
theorem cov_tauC_tauB_noInt (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Cov (tauC q p clus (noInterference y1 y0)) (tauB q p clus (noInterference y1 y0))
      = -((1 / (Fintype.card U : ℝ)) ^ 2 *
            ∑ c, (clusterTotal clus y1 c - clusterTotal clus y0 c) ^ 2) := by
  rw [(𝔇).Cov_congr (tauC_noInt_eq q p clus y1 y0) (tauB_noInt_eq q p clus y1 y0),
    (𝔇).Cov_linear_comb]
  have hdiag : ∀ c, ∑ c', (1 / ((Fintype.card U : ℝ) * q)) *
      (1 / ((Fintype.card U : ℝ) * (1 - q))) *
      (𝔇).Cov (clusterArmTerm p clus y1 y0 c) (bernArmTerm p clus y1 y0 c')
      = (1 / ((Fintype.card U : ℝ) * q)) * (1 / ((Fintype.card U : ℝ) * (1 - q))) *
        -(q * (1 - q) * (clusterTotal clus y1 c - clusterTotal clus y0 c) ^ 2) := by
    intro c
    rw [Finset.sum_eq_single c]
    · rw [cov_arm_bern_same q p hq0 hq1 hp0 hp1]
    · intro c' _ hc'
      rw [Cov_block q p hq0 hq1 hp0 hp1 _ _ (disjoint_arm_bernBlock clus (Ne.symm hc')) _ _
        (clusterArmTerm_dependsOn p clus y1 y0 c) (bernArmTerm_dependsOn p clus y1 y0 c'),
        mul_zero]
    · simp
  simp only [hdiag, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hq : q ≠ 0 := hq0.ne'
  have hq' : 1 - q ≠ 0 := by linarith
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · simp [hn]
  have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Moments

end Mixed
end ExperimentLib
