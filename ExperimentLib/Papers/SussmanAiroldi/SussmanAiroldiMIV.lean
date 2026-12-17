/-
M20: Sussman & Airoldi (arXiv:1702.03578), §6: minimum integrated variance linear unbiased
estimators (MIV LUEs). See `../docs/notes/sussman-airoldi-proof-check.md`.

The integrated variance is taken with respect to a finite nonnegative weighting `q` of outcome
functions `Y s` in the model (a finite prior; `ivar` in `LinearUnbiased.lean`). The paper's
"prior uncorrelated across units" (mean zero) is the hypothesis that cross-unit second moments
vanish, `∑ₛ qₛ Yₛᵢ(z) Yₛⱼ(z) = 0` for `i ≠ j`.

**Exposure models (Theorem 6.1 part 1, Theorem 6.6 (NIA), and the connections).** For an
exposure map `e` and reference assignments `z¹ᵢ`, `z⁰ᵢ`, the model `ExpoSpec e` (outcomes depend
only on the exposure) and the target `contrast` (`(1/n) ∑ᵢ (Yᵢ(z¹ᵢ) − Yᵢ(z⁰ᵢ))`):
* `expoHT_isLUE`, `expo_exists_lue_iff`: the exposure HT estimator is unbiased, and an LUE exists
  iff both reference exposures have positive probability for every unit.
* `expoHT_isMIV`: the exposure HT estimator is the MIV LUE for every prior that is uncorrelated
  across units, whatever the variances.
Instances: `ht_isMIV_sutva` (Theorem 6.1 part 1: HT under SUTVA), `tauHat_isMIV` (this project's
`tauHat` is the MIV LUE of the GATE when interference stays within clusters, i.e. M12's `B` has no
cut mass), `nia_isMIV` / `snia_isMIV` (Theorem 6.6), and `htExp_fullExp_isMIV` (Ugander et
al.'s full-neighborhood exposure estimator is the MIV LUE of the GATE under NIA).
-/
module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiLUE
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U Ω : Type*} [Fintype U] [DecidableEq U] [Fintype Ω]

/-! ### Exposure models -/

section Expo

variable {Δ : Type*} [DecidableEq Δ]

/-- [Outcomes depend on the assignment only through the exposure](goal) `e i z` (Aronow & Samii's
properly specified exposure mapping, stated on `μ`). -/
def ExpoSpec (e : U → (U → Bool) → Δ) (μ : U → (U → Bool) → ℝ) : Prop :=
  ∀ i z z', e i z = e i z' → μ i z = μ i z'

/-- The [average contrast](goal) `(1/n) ∑ᵢ (μᵢ(z¹ᵢ) − μᵢ(z⁰ᵢ))` between [two reference
assignments per unit](hyp:z1,z0). `dirEffect` and `gate` are instances. -/
noncomputable def contrast (z1 z0 : U → U → Bool) (μ : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (μ i (z1 i) - μ i (z0 i))

variable (D : FiniteDesign Ω) (a : Ω → U → Bool) (e : U → (U → Bool) → Δ)

/-- The [probability that unit `i` receives the exposure of its reference assignment](goal)
`zᵏᵢ`. -/
noncomputable def expoPr (zk : U → U → Bool) (i : U) : ℝ :=
  D.Pr (fun ω => e i (a ω) = e i (zk i))

/-- The [exposure HT weight as a function of the assignment](goal):
`(1/n)(1{eᵢ(z) = eᵢ(z¹ᵢ)}/π¹ᵢ − 1{eᵢ(z) = eᵢ(z⁰ᵢ)}/π⁰ᵢ)`. -/
noncomputable def expoHTfun (z1 z0 : U → U → Bool) (i : U) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) *
    ((if e i z = e i (z1 i) then 1 else 0) / expoPr D a e z1 i
      - (if e i z = e i (z0 i) then 1 else 0) / expoPr D a e z0 i)

/-- The [exposure HT estimator weights](goal) (Aronow & Samii's contrast estimator). -/
noncomputable def expoHT (z1 z0 : U → U → Bool) : Ω → U → ℝ :=
  fun ω i => expoHTfun D a e z1 z0 i (a ω)

omit [Fintype U] [DecidableEq U] in
/-- An event of probability zero never occurs on the support. -/
lemma not_of_Pr_eq_zero {P : Ω → Prop} [DecidablePred P] (h : D.Pr P = 0) {ω : Ω}
    (hω : D.p ω ≠ 0) : ¬ P ω := by
  intro hP
  unfold FiniteDesign.Pr FiniteDesign.E at h
  have hnn : ∀ ω ∈ Finset.univ, 0 ≤ D.p ω * FiniteDesign.ind P ω := fun ω _ =>
    mul_nonneg (D.p_nonneg ω) (by unfold FiniteDesign.ind; split_ifs <;> norm_num)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h ω (Finset.mem_univ _)
  simp [FiniteDesign.ind, hP, hω] at this

omit [DecidableEq U] in
/-- **The exposure HT estimator is unbiased.** If [every unit has positive probability of both
reference exposures](hyp:h1,h0), [the exposure HT estimator is an LUE of the contrast over
`ExpoSpec e`](goal). -/
theorem expoHT_isLUE (z1 z0 : U → U → Bool) (h1 : ∀ i, 0 < expoPr D a e z1 i)
    (h0 : ∀ i, 0 < expoPr D a e z0 i) :
    IsLUE D a (ExpoSpec e) (contrast z1 z0) (expoHT D a e z1 z0) := by
  intro μ hμ
  unfold linEst contrast
  rw [FiniteDesign.E_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpt : ∀ ω, expoHT D a e z1 z0 ω i * μ i (a ω)
      = (1 / (Fintype.card U : ℝ)) *
        (μ i (z1 i) / expoPr D a e z1 i * FiniteDesign.ind (fun ω => e i (a ω) = e i (z1 i)) ω
          - μ i (z0 i) / expoPr D a e z0 i
            * FiniteDesign.ind (fun ω => e i (a ω) = e i (z0 i)) ω) := by
    intro ω
    have e1 : FiniteDesign.ind (fun ω => e i (a ω) = e i (z1 i)) ω * μ i (a ω)
        = FiniteDesign.ind (fun ω => e i (a ω) = e i (z1 i)) ω * μ i (z1 i) := by
      unfold FiniteDesign.ind; split_ifs with h
      · rw [hμ i _ _ h]
      · simp
    have e0 : FiniteDesign.ind (fun ω => e i (a ω) = e i (z0 i)) ω * μ i (a ω)
        = FiniteDesign.ind (fun ω => e i (a ω) = e i (z0 i)) ω * μ i (z0 i) := by
      unfold FiniteDesign.ind; split_ifs with h
      · rw [hμ i _ _ h]
      · simp
    calc expoHT D a e z1 z0 ω i * μ i (a ω)
        = (1 / (Fintype.card U : ℝ)) *
          (FiniteDesign.ind (fun ω => e i (a ω) = e i (z1 i)) ω * μ i (a ω) / expoPr D a e z1 i
            - FiniteDesign.ind (fun ω => e i (a ω) = e i (z0 i)) ω * μ i (a ω)
              / expoPr D a e z0 i) := by
          simp only [expoHT, expoHTfun, FiniteDesign.ind]; ring
      _ = _ := by rw [e1, e0]; ring
  rw [D.E_congr hpt, FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul]
  change _ * (_ * expoPr D a e z1 i - _ * expoPr D a e z0 i) = _
  rw [div_mul_cancel₀ _ (h1 i).ne', div_mul_cancel₀ _ (h0 i).ne']

/-- **Existence under an exposure model.** If [the two reference exposures differ for every
unit](hyp:hne), [an LUE of the contrast over `ExpoSpec e` exists iff every unit has positive
probability of both reference exposures](goal). -/
theorem expo_exists_lue_iff (z1 z0 : U → U → Bool) (hne : ∀ i, e i (z1 i) ≠ e i (z0 i)) :
    (∃ w, IsLUE D a (ExpoSpec e) (contrast z1 z0) w) ↔
      ∀ i, 0 < expoPr D a e z1 i ∧ 0 < expoPr D a e z0 i := by
  classical
  constructor
  · rintro ⟨w, hw⟩ i
    have hnn : ∀ zk, 0 ≤ expoPr D a e zk i := fun zk => by
      unfold expoPr FiniteDesign.Pr FiniteDesign.E
      exact Finset.sum_nonneg fun ω _ => mul_nonneg (D.p_nonneg ω)
        (by unfold FiniteDesign.ind; split_ifs <;> norm_num)
    have key : ∀ (zk : U → U → Bool) (s : ℝ), s ≠ 0 →
        (∀ z, e i z = e i (zk i) → (if e i z = e i (z1 i) then 1 else 0)
          - (if e i z = e i (z0 i) then (1 : ℝ) else 0) = s) → 0 < expoPr D a e zk i := by
      intro zk s hs hval
      by_contra hcon
      have hz : expoPr D a e zk i = 0 := le_antisymm (not_lt.mp hcon) (hnn zk)
      let μ : U → (U → Bool) → ℝ := fun j z => if j = i ∧ e i z = e i (zk i) then 1 else 0
      have hμ : ExpoSpec e μ := fun j z z' h => by
        simp only [μ]
        by_cases hj : j = i
        · subst hj; rw [h]
        · simp [hj]
      have h0 := hw.target_eq_zero D a hμ fun ω hω j => by
        simp only [μ]
        rw [if_neg]
        rintro ⟨rfl, h⟩
        exact not_of_Pr_eq_zero D hz hω h
      unfold contrast at h0
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [μ, hj]) (by simp)] at h0
      have hval' := hval (zk i) rfl
      have : μ i (z1 i) - μ i (z0 i) = s := by
        rw [← hval']; simp only [μ, true_and]
        by_cases hA : e i (z1 i) = e i (zk i) <;> by_cases hB : e i (z0 i) = e i (zk i) <;>
          simp [hA, hB, eq_comm]
      rw [this] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · have : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
        exact absurd h (one_div_pos.mpr this).ne'
      · exact hs h
    refine ⟨key z1 1 one_ne_zero fun z hz => ?_, key z0 (-1) (by norm_num) fun z hz => ?_⟩
    · rw [if_pos hz, if_neg (by rw [hz]; exact hne i)]; norm_num
    · rw [if_pos hz, if_neg (by rw [hz]; exact (hne i).symm)]; norm_num
  · intro h
    exact ⟨_, expoHT_isLUE D a e z1 z0 (fun i => (h i).1) (fun i => (h i).2)⟩

omit [DecidableEq U] in
/-- **The exposure HT estimator is the MIV LUE for every uncorrelated prior.** For [a nonnegative
weighting](hyp:hq) of [outcome functions in the exposure model](hyp:hY) that is [uncorrelated
across units](hyp:hunc), and [positive reference-exposure probabilities](hyp:h1,h0), [the
exposure HT estimator has integrated variance no larger than any LUE of the contrast](goal). The
bound holds for every choice of the variances, so no prior information is needed to pick it. -/
theorem expoHT_isMIV {S : Type*} [Fintype S] (z1 z0 : U → U → Bool)
    (h1 : ∀ i, 0 < expoPr D a e z1 i) (h0 : ∀ i, 0 < expoPr D a e z0 i)
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ)
    (hY : ∀ s, ExpoSpec e (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0)
    {w : Ω → U → ℝ} (hw : IsLUE D a (ExpoSpec e) (contrast z1 z0) w) :
    ivar D a q Y (contrast z1 z0) (expoHT D a e z1 z0) ≤ ivar D a q Y (contrast z1 z0) w := by
  refine ivar_le_of_kkt D a q hq Y hY (expoHT_isLUE D a e z1 z0 h1 h0) hw
    (ν := fun i z => expoHTfun D a e z1 z0 i z * ∑ s, q s * Y s i z ^ 2) ?_ ?_
  · intro i z z' hzz
    simp only [expoHTfun, hzz, fun s => hY s i z z' hzz]
  · intro ω _ i
    rw [crossMoment_of_uncorr a q Y _ ω (fun i j hij => hunc (a ω) i j hij) i]
    rfl

end Expo

omit [Fintype U] [DecidableEq U] in
lemma Pr_false_eq (D : FiniteDesign Ω) (f : Ω → Bool) :
    D.Pr (fun ω => f ω = false) = 1 - D.Pr (fun ω => f ω = true) := by
  have h : D.Pr (fun ω => f ω = false) + D.Pr (fun ω => f ω = true) = 1 := by
    unfold FiniteDesign.Pr FiniteDesign.E
    rw [← Finset.sum_add_distrib, ← D.p_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases h : f ω <;> simp [FiniteDesign.ind, h]
  linarith

/-! ### Theorem 6.1, part 1: Horvitz–Thompson under SUTVA -/

section SUTVA

variable (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- The [own-treatment exposure](goal) `eᵢ(z) = zᵢ`. -/
def ownExpo : U → (U → Bool) → Bool := fun i z => z i

omit [Fintype U] [DecidableEq U] in
lemma expoSpec_ownExpo_iff (μ : U → (U → Bool) → ℝ) : ExpoSpec ownExpo μ ↔ SUTVA μ := Iff.rfl

lemma contrast_unitAlloc :
    contrast (U := U) (fun i => unitAlloc i true) (fun _ _ => false) = dirEffect := rfl

/-- The [Horvitz–Thompson weights](goal) `(1/n)(zᵢ/πᵢ − (1 − zᵢ)/(1 − πᵢ))`, `πᵢ = Pr[zᵢ = 1]`
(S&A eq. (5.2)). -/
noncomputable def sutvaHtW : Ω → U → ℝ := fun ω i =>
  (1 / (Fintype.card U : ℝ)) * (treatInd i (a ω) / D.Pr (fun ω => a ω i = true)
    - (1 - treatInd i (a ω)) / (1 - D.Pr (fun ω => a ω i = true)))

lemma expoHT_ownExpo :
    expoHT D a ownExpo (fun i => unitAlloc i true) (fun _ _ => false) = sutvaHtW D a := by
  funext ω i
  have h1 : expoPr D a ownExpo (fun i => unitAlloc i true) i = D.Pr (fun ω => a ω i = true) :=
    D.Pr_congr _ _ fun ω => by simp [ownExpo, unitAlloc]
  have h0 : expoPr D a ownExpo (fun _ _ => false) i = 1 - D.Pr (fun ω => a ω i = true) := by
    rw [← Pr_false_eq D (fun ω => a ω i)]
    exact D.Pr_congr _ _ fun ω => by simp [ownExpo]
  simp only [expoHT, expoHTfun, h1, h0, sutvaHtW, ownExpo, unitAlloc, if_true]
  by_cases h : a ω i = true <;> simp [treatInd, h]

/-- **Theorem 6.1, part 1.** Under SUTVA, if [every unit is treated and in control with positive
probability](hyp:h1,h0), [the Horvitz–Thompson estimator is an LUE of `β̄` and has integrated
variance no larger than any other LUE, for every prior uncorrelated across units](goal). The
paper's display omits the factor `1/n`. -/
theorem ht_isMIV_sutva {S : Type*} [Fintype S] (h1 : ∀ i, 0 < D.Pr (fun ω => a ω i = true))
    (h0 : ∀ i, D.Pr (fun ω => a ω i = true) < 1)
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ) (hY : ∀ s, SUTVA (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0) :
    IsLUE D a SUTVA dirEffect (sutvaHtW D a) ∧
      ∀ w, IsLUE D a SUTVA dirEffect w →
        ivar D a q Y dirEffect (sutvaHtW D a) ≤ ivar D a q Y dirEffect w := by
  have hp1 : ∀ i, 0 < expoPr D a ownExpo (fun i => unitAlloc i true) i := fun i => by
    rw [show expoPr D a ownExpo (fun i => unitAlloc i true) i = D.Pr (fun ω => a ω i = true) from
      D.Pr_congr _ _ fun ω => by simp [ownExpo, unitAlloc]]
    exact h1 i
  have hp0 : ∀ i, 0 < expoPr D a ownExpo (fun _ _ => false) i := fun i => by
    rw [show expoPr D a ownExpo (fun _ _ => false) i = D.Pr (fun ω => a ω i = false) from
      D.Pr_congr _ _ fun ω => by simp [ownExpo], Pr_false_eq D (fun ω => a ω i)]
    linarith [h0 i]
  rw [← expoHT_ownExpo, ← contrast_unitAlloc]
  exact ⟨expoHT_isLUE D a ownExpo _ _ hp1 hp0,
    fun w hw => expoHT_isMIV D a ownExpo _ _ hp1 hp0 q hq Y hY hunc hw⟩

end SUTVA

/-! ### `tauHat` is the MIV LUE of the GATE when interference stays within clusters -/

section TauHat

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The [own-cluster exposure](goal): the assignment restricted to [unit `i`](hyp:i)'s cluster
(everything else set to control). -/
def clusterExpo (clus : U → C) : U → (U → Bool) → (U → Bool) :=
  fun i z j => if clus j = clus i then z j else false

omit [DecidableEq U] [Fintype C] in
/-- [M12's linear model with `B` supported within clusters](hyp:hB) (no cut mass) [depends only
on the own-cluster exposure](goal). -/
theorem linB_expoSpec_cluster (clus : U → C) (a₀ : U → ℝ) (B : U → U → ℝ)
    (hB : ∀ i j, clus i ≠ clus j → B i j = 0) :
    ExpoSpec (clusterExpo clus) (linB a₀ B) := by
  intro i z z' h
  simp only [linB]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : clus j = clus i
  · have := congrFun h j
    simp only [clusterExpo, if_pos hj] at this
    rw [this]
  · rw [hB i j (Ne.symm hj), zero_mul, zero_mul]

omit [Fintype U] [DecidableEq U] [Fintype C] in
lemma clusterExpo_lift_iff (clus : U → C) (i : U) (Z : C → Bool) (b : Bool) :
    clusterExpo clus i (lift clus Z) = clusterExpo clus i (fun _ => b) ↔ Z (clus i) = b := by
  constructor
  · intro h
    have := congrFun h i
    simpa [clusterExpo, lift] using this
  · intro h
    funext j
    by_cases hj : clus j = clus i <;> simp [clusterExpo, lift, hj, h]

/-- The [weights of `tauHat`](goal) as a linear estimator. -/
noncomputable def tauW (p : ℝ) (clus : U → C) : (C → Bool) → U → ℝ := fun Z i =>
  (1 / (Fintype.card U : ℝ)) * (unitTreatInd clus i Z / p - (1 - unitTreatInd clus i Z) / (1 - p))

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma linEst_tauW (p : ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ) (Z : C → Bool) :
    linEst (lift clus) (tauW p clus) μ Z = tauHat p clus μ Z := by
  simp only [linEst, tauW, tauHat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq U] in
lemma expoHT_clusterExpo (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) :
    expoHT (design (C := C) p hp0.le hp1.le) (lift clus) (clusterExpo clus)
      (fun _ _ => true) (fun _ _ => false) = tauW p clus := by
  funext Z i
  have hPr : ∀ b : Bool, expoPr (design (C := C) p hp0.le hp1.le) (lift clus) (clusterExpo clus)
      (fun _ _ => b) i = if b then p else 1 - p := by
    intro b
    have hc : expoPr (design (C := C) p hp0.le hp1.le) (lift clus) (clusterExpo clus)
        (fun _ _ => b) i = (design (C := C) p hp0.le hp1.le).Pr (fun Z => Z (clus i) = b) :=
      FiniteDesign.Pr_congr _ _ _ fun Z => clusterExpo_lift_iff clus i Z b
    rw [hc]
    have hE : (design (C := C) p hp0.le hp1.le).Pr (fun Z => Z (clus i) = true) = p :=
      E_unitTreatInd_design clus p hp0 hp1 i
    cases b
    · rw [if_neg (by decide), Pr_false_eq (design (C := C) p hp0.le hp1.le)
      (fun Z : C → Bool => Z (clus i)), hE]
    · rw [if_pos rfl, hE]
  simp only [expoHT, expoHTfun, hPr, if_true, Bool.false_eq_true, if_false, tauW,
    clusterExpo_lift_iff]
  cases h : Z (clus i) <;> simp [unitTreatInd, treatInd, h]

omit [DecidableEq U] in
/-- **`tauHat` is the MIV LUE of the GATE under within-cluster interference.** Under Bernoulli(`p`)
cluster randomization with [`0 < p < 1`](hyp:hp0,hp1), over outcomes that depend only on the
treatments in the unit's own cluster (which include M12's `linB` with no cut mass,
`linB_expoSpec_cluster`), [`tauHat` is unbiased for the GATE and has integrated variance no
larger than any other LUE, for every prior uncorrelated across units](goal). -/
theorem tauHat_isMIV {S : Type*} [Fintype S] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : U → C) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ)
    (hY : ∀ s, ExpoSpec (clusterExpo clus) (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0) :
    (∀ μ, ExpoSpec (clusterExpo clus) μ →
      (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ) = gate μ) ∧
    ∀ w, IsLUE (design (C := C) p hp0.le hp1.le) (lift clus) (ExpoSpec (clusterExpo clus)) gate w →
      ivar (design (C := C) p hp0.le hp1.le) (lift clus) q Y gate (tauW p clus)
        ≤ ivar (design (C := C) p hp0.le hp1.le) (lift clus) q Y gate w := by
  set D := design (C := C) p hp0.le hp1.le
  have hPr : ∀ (b : Bool) i, expoPr D (lift clus) (clusterExpo clus) (fun _ _ => b) i
      = if b then p else 1 - p := by
    intro b i
    have hc : expoPr D (lift clus) (clusterExpo clus) (fun _ _ => b) i
        = D.Pr (fun Z => Z (clus i) = b) :=
      FiniteDesign.Pr_congr _ _ _ fun Z => clusterExpo_lift_iff clus i Z b
    rw [hc]
    have hE : D.Pr (fun Z => Z (clus i) = true) = p := E_unitTreatInd_design clus p hp0 hp1 i
    cases b
    · rw [if_neg (by decide), Pr_false_eq D (fun Z : C → Bool => Z (clus i)), hE]
    · rw [if_pos rfl, hE]
  have h1 : ∀ i, 0 < expoPr D (lift clus) (clusterExpo clus) (fun _ _ => true) i :=
    fun i => by rw [hPr]; exact hp0
  have h0 : ∀ i, 0 < expoPr D (lift clus) (clusterExpo clus) (fun _ _ => false) i :=
    fun i => by rw [hPr]; simp; linarith
  have hgate : contrast (U := U) (fun _ _ => true) (fun _ _ => false) = gate := rfl
  have hLUE := expoHT_isLUE D (lift clus) (clusterExpo clus) _ _ h1 h0
  rw [expoHT_clusterExpo p hp0 hp1 clus, hgate] at hLUE
  refine ⟨fun μ hμ => ?_, fun w hw => ?_⟩
  · rw [← hLUE μ hμ]
    exact D.E_congr fun Z => (linEst_tauW p clus μ Z).symm
  · have := expoHT_isMIV D (lift clus) (clusterExpo clus) _ _ h1 h0 q hq Y hY hunc
      (w := w) (by rw [hgate]; exact hw)
    rwa [expoHT_clusterExpo p hp0 hp1 clus, hgate] at this

end TauHat

/-! ### Theorem 6.6: NIA and SNIA -/

section NIA

variable (g : InNbhd U) (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- The [local-pattern exposure](goal): own treatment and the set of treated in-neighbors. -/
def nbrExpo : U → (U → Bool) → Bool × Finset U :=
  fun i z => (z i, (g.N i).filter (fun j => z j = true))

/-- The [SNIA exposure](goal): own treatment and treated degree. -/
def sniaExpo : U → (U → Bool) → Bool × ℕ := fun i z => (z i, g.tdeg z i)

omit [Fintype U] in
lemma expoSpec_nbrExpo_iff (μ : U → (U → Bool) → ℝ) : ExpoSpec (nbrExpo g) μ ↔ NIA g μ := by
  constructor
  · intro h i z z' h1 h2
    refine h i z z' (Prod.ext h1 ?_)
    exact Finset.filter_congr fun j hj => by rw [h2 j hj]
  · intro h i z z' he
    simp only [nbrExpo, Prod.mk.injEq] at he
    refine h i z z' he.1 fun j hj => ?_
    have := congrArg (fun s => j ∈ s) he.2
    simp only [Finset.mem_filter, hj, true_and, eq_iff_iff] at this
    cases hz : z j <;> cases hz' : z' j <;> simp_all

omit [Fintype U] in
lemma expoSpec_sniaExpo_iff (μ : U → (U → Bool) → ℝ) :
    ExpoSpec (sniaExpo g) μ ↔ DependsOnTDeg g μ := by
  constructor
  · intro h i z z' h1 h2; exact h i z z' (Prod.ext h1 h2)
  · intro h i z z' he
    simp only [sniaExpo, Prod.mk.injEq] at he
    exact h i z z' he.1 he.2

omit [Fintype U] in
lemma nbrExpo_eq_iff (i : U) (z : U → Bool) (t : Bool) :
    nbrExpo g i z = nbrExpo g i (unitAlloc i t) ↔ z i = t ∧ g.tdeg z i = 0 := by
  have hu : (g.N i).filter (fun j => unitAlloc i t j = true) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j hj => by simp [unitAlloc, InNbhd.mem_ne hj]
  simp only [nbrExpo, unitAlloc_self, hu, Prod.mk.injEq, InNbhd.tdeg, Finset.card_eq_zero]

omit [Fintype U] in
lemma sniaExpo_eq_iff (i : U) (z : U → Bool) (t : Bool) :
    sniaExpo g i z = sniaExpo g i (unitAlloc i t) ↔ z i = t ∧ g.tdeg z i = 0 := by
  simp only [sniaExpo, unitAlloc_self, g.tdeg_unitAlloc_self, Prod.mk.injEq]

/-- Any exposure that singles out the cells `(t, 0)` gives the stratified HT estimator at
`d = 0`. -/
lemma expoHT_eq_stratHT_zero {Δ : Type*} [DecidableEq Δ] (e : U → (U → Bool) → Δ)
    (he : ∀ i z t, e i z = e i (unitAlloc i t) ↔ z i = t ∧ g.tdeg z i = 0) :
    expoHT D a e (fun i => unitAlloc i true) (fun i => unitAlloc i false)
      = stratHT g D a (fun _ => 0) := by
  funext ω i
  have hp : ∀ t, expoPr D a e (fun i => unitAlloc i t) i = prop D (degExpo g a) id i (t, 0) :=
    fun t => D.Pr_congr _ _ fun ω => by simp [he, expo, degExpo]
  simp only [expoHT, expoHTfun, stratHT, hp, expoInd_degExpo]
  simp only [he]

/-- **Theorem 6.6 (NIA).** If [both cells `(zᵢ, dᵢᶻ) = (1, 0)`, `(0, 0)` have positive probability
for every unit](hyp:hπ), then for every prior over NIA outcomes that is [uncorrelated across
units](hyp:hunc), [the HT estimator on those cells, `(2zᵢ − 1) 1{dᵢᶻ = 0}/(n Pr[zᵢ, dᵢᶻ = 0])`, has
integrated variance no larger than any LUE of `β̄` over NIA](goal). -/
theorem nia_isMIV {S : Type*} [Fintype S]
    (hπ : ∀ i, 0 < prop D (degExpo g a) id i (true, 0) ∧
      0 < prop D (degExpo g a) id i (false, 0))
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ) (hY : ∀ s, NIA g (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0)
    {w : Ω → U → ℝ} (hw : IsLUE D a (NIA g) dirEffect w) :
    ivar D a q Y dirEffect (stratHT g D a (fun _ => 0)) ≤ ivar D a q Y dirEffect w := by
  have hE := expoHT_eq_stratHT_zero g D a (nbrExpo g) (nbrExpo_eq_iff g)
  have hp : ∀ t i, expoPr D a (nbrExpo g) (fun i => unitAlloc i t) i
      = prop D (degExpo g a) id i (t, 0) :=
    fun t i => D.Pr_congr _ _ fun ω => by simp [nbrExpo_eq_iff, expo, degExpo]
  have hc : contrast (U := U) (fun i => unitAlloc i true) (fun i => unitAlloc i false)
      = dirEffect := by
    funext μ; simp only [contrast, dirEffect, unitAlloc_false]
  have hM : ∀ μ, ExpoSpec (nbrExpo g) μ ↔ NIA g μ := expoSpec_nbrExpo_iff g
  have := expoHT_isMIV D a (nbrExpo g) (fun i => unitAlloc i true) (fun i => unitAlloc i false)
    (fun i => by rw [hp]; exact (hπ i).1) (fun i => by rw [hp]; exact (hπ i).2) q hq Y
    (fun s => (hM _).2 (hY s)) hunc (w := w) (by
      rw [hc]; intro μ hμ; exact hw μ ((hM μ).1 hμ))
  rwa [hE, hc] at this

/-- **Theorem 6.6 (SNIA).** The same estimator is the MIV LUE of `β̄` over outcomes that depend
only on own treatment and treated degree, for every uncorrelated prior. -/
theorem snia_isMIV {S : Type*} [Fintype S]
    (hπ : ∀ i, 0 < prop D (degExpo g a) id i (true, 0) ∧
      0 < prop D (degExpo g a) id i (false, 0))
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ)
    (hY : ∀ s, DependsOnTDeg g (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0)
    {w : Ω → U → ℝ} (hw : IsLUE D a (DependsOnTDeg g) dirEffect w) :
    ivar D a q Y dirEffect (stratHT g D a (fun _ => 0)) ≤ ivar D a q Y dirEffect w := by
  have hE := expoHT_eq_stratHT_zero g D a (sniaExpo g) (sniaExpo_eq_iff g)
  have hp : ∀ t i, expoPr D a (sniaExpo g) (fun i => unitAlloc i t) i
      = prop D (degExpo g a) id i (t, 0) :=
    fun t i => D.Pr_congr _ _ fun ω => by simp [sniaExpo_eq_iff, expo, degExpo]
  have hc : contrast (U := U) (fun i => unitAlloc i true) (fun i => unitAlloc i false)
      = dirEffect := by
    funext μ; simp only [contrast, dirEffect, unitAlloc_false]
  have hM : ∀ μ, ExpoSpec (sniaExpo g) μ ↔ DependsOnTDeg g μ := expoSpec_sniaExpo_iff g
  have := expoHT_isMIV D a (sniaExpo g) (fun i => unitAlloc i true) (fun i => unitAlloc i false)
    (fun i => by rw [hp]; exact (hπ i).1) (fun i => by rw [hp]; exact (hπ i).2) q hq Y
    (fun s => (hM _).2 (hY s)) hunc (w := w) (by
      rw [hc]; intro μ hμ; exact hw μ ((hM μ).1 hμ))
  rwa [hE, hc] at this

end NIA

/-! ### Ugander et al.'s full-neighborhood exposure estimator is the MIV LUE of the GATE -/

section Ugander

variable (G : Graph U) (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- The [closed-neighborhood exposure](goal): the assignment restricted to `{i} ∪ Nᵢ`. -/
def cnbhdExpo : U → (U → Bool) → (U → Bool) :=
  fun i z j => if j ∈ G.cnbhd i then z j else false

omit [Fintype U] in
lemma expoSpec_cnbhdExpo_iff (μ : U → (U → Bool) → ℝ) :
    ExpoSpec (cnbhdExpo G) μ ↔ NIA G.toInNbhd μ := by
  constructor
  · intro h i z z' h1 h2
    refine h i z z' (funext fun j => ?_)
    simp only [cnbhdExpo]
    split_ifs with hj
    · rcases (Graph.mem_cnbhd G).1 hj with rfl | hj
      · exact h1
      · exact h2 j hj
    · rfl
  · intro h i z z' he
    have hj : ∀ j ∈ G.cnbhd i, z j = z' j := fun j hj => by
      have := congrFun he j; simpa [cnbhdExpo, hj] using this
    exact h i z z' (hj i (G.mem_cnbhd_self i)) fun j hj' =>
      hj j ((Graph.mem_cnbhd G).2 (Or.inr hj'))

omit [Fintype U] in
lemma cnbhdExpo_eq_iff (i : U) (z : U → Bool) (b : Bool) :
    cnbhdExpo G i z = cnbhdExpo G i (fun _ => b) ↔ fullExp G b i z := by
  constructor
  · intro h j hj
    have := congrFun h j; simpa [cnbhdExpo, hj] using this
  · intro h; funext j
    simp only [cnbhdExpo]; split_ifs with hj
    · exact h j hj
    · rfl

omit [DecidableEq U] in
lemma gate_eq_contrast :
    gate (U := U) = contrast (fun _ _ => true) (fun _ _ => false) := rfl

/-- [Ugander et al.'s HT estimator with full-neighborhood exposure is the exposure HT estimator
for the closed-neighborhood exposure](goal). -/
lemma linEst_expoHT_cnbhd (μ : U → (U → Bool) → ℝ) (ω : Ω) :
    linEst a (expoHT D a (cnbhdExpo G) (fun _ _ => true) (fun _ _ => false)) μ ω
      = htExp D a (fullExp G true) (fullExp G false) μ ω := by
  have hp : ∀ b i, expoPr D a (cnbhdExpo G) (fun _ _ => b) i
      = expProb D a (fullExp G b) i := fun b i =>
        D.Pr_congr _ _ fun ω => cnbhdExpo_eq_iff G i _ b
  simp only [linEst, expoHT, expoHTfun, htExp, hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [expInd, FiniteDesign.ind, cnbhdExpo_eq_iff]
  ring

/-- **Full-neighborhood exposure HT is the MIV LUE of the GATE under NIA.** If [every unit's
closed neighborhood is fully treated and fully in control with positive probability](hyp:h1,h0),
then over NIA outcomes [Ugander et al.'s estimator is unbiased for the GATE and has integrated
variance no larger than any other LUE, for every prior uncorrelated across units](goal). -/
theorem htExp_fullExp_isMIV {S : Type*} [Fintype S]
    (h1 : ∀ i, 0 < expProb D a (fullExp G true) i) (h0 : ∀ i, 0 < expProb D a (fullExp G false) i)
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ) (hY : ∀ s, NIA G.toInNbhd (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0) :
    (∀ μ, NIA G.toInNbhd μ → D.E (htExp D a (fullExp G true) (fullExp G false) μ) = gate μ) ∧
    ∀ w, IsLUE D a (NIA G.toInNbhd) gate w →
      ivar D a q Y gate (expoHT D a (cnbhdExpo G) (fun _ _ => true) (fun _ _ => false))
        ≤ ivar D a q Y gate w := by
  have hp : ∀ b i, expoPr D a (cnbhdExpo G) (fun _ _ => b) i
      = expProb D a (fullExp G b) i := fun b i =>
        D.Pr_congr _ _ fun ω => cnbhdExpo_eq_iff G i _ b
  have hp1 : ∀ i, 0 < expoPr D a (cnbhdExpo G) (fun _ _ => true) i := fun i => by
    rw [hp]; exact h1 i
  have hp0 : ∀ i, 0 < expoPr D a (cnbhdExpo G) (fun _ _ => false) i := fun i => by
    rw [hp]; exact h0 i
  have hM : ∀ μ, ExpoSpec (cnbhdExpo G) μ ↔ NIA G.toInNbhd μ := expoSpec_cnbhdExpo_iff G
  refine ⟨fun μ hμ => ?_, fun w hw => ?_⟩
  · rw [← D.E_congr (linEst_expoHT_cnbhd G D a μ), gate_eq_contrast]
    exact expoHT_isLUE D a (cnbhdExpo G) _ _ hp1 hp0 μ ((hM μ).2 hμ)
  · rw [gate_eq_contrast] at hw ⊢
    exact expoHT_isMIV D a (cnbhdExpo G) _ _ hp1 hp0 q hq Y (fun s => (hM _).2 (hY s)) hunc
      (fun μ hμ => hw μ ((hM μ).1 hμ))

end Ugander

end ExperimentLib
