/-
M20: Sussman & Airoldi (arXiv:1702.03578), §6.2: MIV LUEs under SANIA, and the constant-prior
results. See `docs/notes/sussman-airoldi-proof-check.md`.

* **Theorem 6.2** (`sania_isMIV`): for a prior on SANIA parameters that is uncorrelated across
  units, the MIV LUE of `β̄` has weights `(C_{i,d}/∑_d C_{i,d}) (2zᵢ − 1)/(n Pr[zᵢ, dᵢᶻ = d])` with
  `C_{i,d} = (σᵢ(0,d)/πᵢ(0,d) + σᵢ(1,d)/πᵢ(1,d))⁻¹`. `mivSania_eq_sum` writes it as a weighted
  average of degree-stratified HT estimators (the paper's reading).
* **Proposition 6.5** (`stratNaive_isLUE`, `stratNaive_exact`, `stratNaive_isMIV`): on a
  vertex-transitive network with an automorphism-invariant design supported on balanced
  assignments, the stratified difference in means is an LUE of `β̄` under SANIA and has zero
  integrated variance for every prior under which the parameters are equal across units.
  Unbiasedness is proved by averaging over automorphisms, which avoids the paper's orbit
  counting; optimality is immediate because the estimate equals `β` exactly.
* **Theorem 6.1, part 2** (`dim_isMIV_sutva`): under SUTVA and a design invariant under
  relabeling units with support excluding `0` and `1`, the difference in means (`dimW`) is an
  LUE with zero integrated variance under every constant-parameter prior. Proved as the paper
  does, through Proposition 6.5 on the empty network (`stratNaive_empty`).
* `miv_not_unique`: the MIV LUE of Theorem 6.1 part 2 (and Proposition 6.5) is not unique. On
  three units with the design uniform on `e₀, e₁, e₂`, a second LUE, different from the difference
  in means, also has zero integrated variance.
-/
module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiMIV
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (E_congr_supp)

namespace ExperimentLib

variable {U Ω : Type*} [Fintype U] [DecidableEq U] [Fintype Ω]

omit [DecidableEq U] in
/-- The [integrated MSE is nonnegative](goal) for [a nonnegative weighting](hyp:hq). -/
lemma ivar_nonneg {S : Type*} [Fintype S] (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ)
    (τ : (U → (U → Bool) → ℝ) → ℝ) (w : Ω → U → ℝ) : 0 ≤ ivar D a q Y τ w :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hq s)
    (Finset.sum_nonneg fun ω _ => mul_nonneg (D.p_nonneg ω) (sq_nonneg _))

/-! ### Theorem 6.2 -/

section Thm62

variable (g : InNbhd U) (D : FiniteDesign Ω) (a : Ω → U → Bool)
variable {S : Type*} [Fintype S] (q : S → ℝ) (αs βs : S → U → ℝ) (Γs : S → U → ℕ → ℝ)

/-- The [prior draws](goal): SANIA outcomes with parameters `(αₛ, βₛ, Γₛ)`. -/
noncomputable def saniaDraw : S → U → (U → Bool) → ℝ :=
  fun s => saniaOut g (αs s) (βs s) (Γs s)

/-- The [prior second moment of unit `i`'s outcome in cell `(t, d)`](goal), the paper's
`Σ(z)ᵢᵢ` for any `z` with `zᵢ = t`, `dᵢᶻ = d`. -/
noncomputable def cellVar (i : U) (t : Bool) (d : ℕ) : ℝ :=
  ∑ s, q s * (αs s i + βs s i * (if t then 1 else 0) + Γs s i d) ^ 2

/-- The [cell probability](goal) `Pr[zᵢ = t, dᵢᶻ = d]`. -/
noncomputable def cellPr (i : U) (t : Bool) (d : ℕ) : ℝ := prop D (degExpo g a) id i (t, d)

/-- The paper's [`C_{i,d}`](goal) (the display labelled `eq:HTscale` in Theorem 6.2), zero
unless both cells have positive probability. -/
noncomputable def cellC (i : U) (d : ℕ) : ℝ :=
  if 0 < cellPr g D a i true d ∧ 0 < cellPr g D a i false d then
    (cellVar q αs βs Γs i true d / cellPr g D a i true d
      + cellVar q αs βs Γs i false d / cellPr g D a i false d)⁻¹
  else 0

/-- [`∑_d C_{i,d}`](goal) over the possible treated degrees `0, …, n − 1`. -/
noncomputable def cellCsum (i : U) : ℝ :=
  ∑ d ∈ range (Fintype.card U), cellC g D a q αs βs Γs i d

/-- The [Theorem 6.2 weight](goal) of a unit in cell `(t, d)`:
`(C_{i,d}/∑C)(2t − 1)/(n Pr[zᵢ = t, dᵢᶻ = d])` (eq. (6.3)). -/
noncomputable def mivSaniaFun (i : U) (t : Bool) (d : ℕ) : ℝ :=
  cellC g D a q αs βs Γs i d / cellCsum g D a q αs βs Γs i *
    ((if t then 1 else -1) / ((Fintype.card U : ℝ) * cellPr g D a i t d))

/-- The [Theorem 6.2 estimator weights](goal). -/
noncomputable def mivSania : Ω → U → ℝ :=
  fun ω i => mivSaniaFun g D a q αs βs Γs i (a ω i) (g.tdeg (a ω) i)

omit [Fintype U] [Fintype Ω] in
lemma sq_saniaDraw (i : U) (z : U → Bool) :
    ∑ s, q s * saniaDraw g αs βs Γs s i z ^ 2 = cellVar q αs βs Γs i (z i) (g.tdeg z i) := by
  simp [saniaDraw, saniaOut, cellVar, treatInd]

variable {g D a q αs βs Γs}

omit [Fintype U] in
lemma cellC_ne_zero {i : U} {d : ℕ} (h : cellC g D a q αs βs Γs i d ≠ 0) :
    0 < cellPr g D a i true d ∧ 0 < cellPr g D a i false d := by
  by_contra hc
  exact h (by simp only [cellC, if_neg hc])

omit [Fintype U] in
lemma cellC_mul {i : U} {d : ℕ} (hσ : ∀ i t d, 0 < cellVar q αs βs Γs i t d)
    (h1 : 0 < cellPr g D a i true d) (h0 : 0 < cellPr g D a i false d) :
    cellC g D a q αs βs Γs i d * (cellVar q αs βs Γs i true d / cellPr g D a i true d
      + cellVar q αs βs Γs i false d / cellPr g D a i false d) = 1 := by
  rw [cellC, if_pos ⟨h1, h0⟩]
  refine inv_mul_cancel₀ (ne_of_gt ?_)
  exact add_pos (div_pos (hσ _ _ _) h1) (div_pos (hσ _ _ _) h0)

omit [Fintype U] in
lemma cellC_nonneg (hq : ∀ s, 0 ≤ q s) (i : U) (d : ℕ) : 0 ≤ cellC g D a q αs βs Γs i d := by
  unfold cellC
  split_ifs with h
  · have hv : ∀ t, 0 ≤ cellVar q αs βs Γs i t d := fun t =>
      Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (sq_nonneg _)
    exact inv_nonneg.mpr (add_nonneg (div_nonneg (hv _) h.1.le) (div_nonneg (hv _) h.2.le))
  · exact le_rfl

lemma cellPr_eq_zero_of_ge {i : U} {t : Bool} {d : ℕ} (hd : Fintype.card U ≤ d) :
    cellPr g D a i t d = 0 := by
  unfold cellPr prop FiniteDesign.Pr FiniteDesign.E
  refine Finset.sum_eq_zero fun ω _ => ?_
  have : expo (degExpo g a) id i ω ≠ (t, d) := by
    intro h
    have := congrArg Prod.snd h
    simp only [expo, degExpo, id] at this
    exact absurd (this ▸ g.tdeg_lt_card (a ω) i) (not_lt.mpr hd)
  simp [FiniteDesign.ind, this]

lemma cellCsum_pos (hq : ∀ s, 0 ≤ q s) (hσ : ∀ i t d, 0 < cellVar q αs βs Γs i t d) {i : U}
    (hex : ∃ d, 0 < cellPr g D a i true d ∧ 0 < cellPr g D a i false d) :
    0 < cellCsum g D a q αs βs Γs i := by
  obtain ⟨d, h1, h0⟩ := hex
  have hd : d < Fintype.card U := by
    by_contra h
    exact absurd (cellPr_eq_zero_of_ge (g := g) (D := D) (a := a) (i := i) (t := true)
      (not_lt.mp h)) h1.ne'
  refine Finset.sum_pos' (fun d _ => cellC_nonneg hq i d) ⟨d, Finset.mem_range.mpr hd, ?_⟩
  rw [cellC, if_pos ⟨h1, h0⟩]
  exact inv_pos.mpr (add_pos (div_pos (hσ _ _ _) h1) (div_pos (hσ _ _ _) h0))

variable (g D a q αs βs Γs)

/-- **The Theorem 6.2 estimator is a weighted average of stratified HT estimators** with weights
`C_{i,d}/∑_d C_{i,d}` (the paper's remark after Theorem 6.2). -/
theorem mivSania_eq_sum (ω : Ω) (i : U) :
    mivSania g D a q αs βs Γs ω i
      = ∑ d ∈ range (Fintype.card U), cellC g D a q αs βs Γs i d / cellCsum g D a q αs βs Γs i
          * stratHT g D a (fun _ => d) ω i := by
  have hd := g.tdeg_lt_card (a ω) i
  rw [Finset.sum_eq_single (g.tdeg (a ω) i)]
  · simp only [mivSania, mivSaniaFun, stratHT, expoInd_degExpo, cellPr]
    cases a ω i <;> simp <;> first | ring1 | (left; ring1)
  · intro d _ hne
    simp only [stratHT, expoInd_degExpo]
    rw [if_neg (fun h => hne h.2.symm), if_neg (fun h => hne h.2.symm)]
    simp
  · intro h; exact absurd (Finset.mem_range.mpr hd) h

variable {g D a q αs βs Γs}

/-- The design expectation of `mivSania` against a cell function. -/
lemma E_mivSania_mul (X : Ω → ℝ) (i : U) :
    D.E (fun ω => mivSania g D a q αs βs Γs ω i * X ω)
      = ∑ d ∈ range (Fintype.card U), cellC g D a q αs βs Γs i d / cellCsum g D a q αs βs Γs i
          * ((1 / (Fintype.card U : ℝ)) *
            (D.E (fun ω => expoInd (degExpo g a) id i (true, d) ω * X ω) / cellPr g D a i true d
              - D.E (fun ω => expoInd (degExpo g a) id i (false, d) ω * X ω)
                / cellPr g D a i false d)) := by
  simp only [mivSania_eq_sum, Finset.sum_mul]
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold FiniteDesign.E
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [stratHT, cellPr]; ring

omit [Fintype U] in
lemma cellC_mul_div_self {i : U} {d : ℕ} (t : Bool) :
    cellC g D a q αs βs Γs i d * (cellPr g D a i t d / cellPr g D a i t d)
      = cellC g D a q αs βs Γs i d := by
  by_cases hC : cellC g D a q αs βs Γs i d = 0
  · rw [hC, zero_mul]
  · have := cellC_ne_zero hC
    cases t
    · rw [div_self this.2.ne', mul_one]
    · rw [div_self this.1.ne', mul_one]

/-- **Theorem 6.2.** Suppose [the prior is a nonnegative weighting](hyp:hq) of [SANIA
outcomes](hyp:hΓ0) that is [uncorrelated across units](hyp:hunc), with [positive cell second
moments](hyp:hσ), and that [an LUE exists](hyp:hex) (Proposition 5.4). Then [the weights
`(C_{i,d}/∑C)(2zᵢ − 1)/(n Pr[zᵢ, dᵢᶻ])` define an LUE of `β̄` whose integrated variance is no
larger than that of any other LUE](goal). -/
theorem sania_isMIV (hq : ∀ s, 0 ≤ q s) (hΓ0 : ∀ s i, Γs s i 0 = 0)
    (hunc : ∀ z i j, i ≠ j →
      ∑ s, q s * saniaDraw g αs βs Γs s i z * saniaDraw g αs βs Γs s j z = 0)
    (hσ : ∀ i t d, 0 < cellVar q αs βs Γs i t d)
    (hex : ∀ i, ∃ d, 0 < cellPr g D a i true d ∧ 0 < cellPr g D a i false d) :
    IsLUE D a (SANIA g) dirEffect (mivSania g D a q αs βs Γs) ∧
      ∀ w, IsLUE D a (SANIA g) dirEffect w →
        ivar D a q (saniaDraw g αs βs Γs) dirEffect (mivSania g D a q αs βs Γs)
          ≤ ivar D a q (saniaDraw g αs βs Γs) dirEffect w := by
  have hCs : ∀ i, 0 < cellCsum g D a q αs βs Γs i := fun i => cellCsum_pos hq hσ (hex i)
  -- unbiasedness via C1, C2, C3′
  have hLUE : IsLUE D a (SANIA g) dirEffect (mivSania g D a q αs βs Γs) := by
    rw [sania_isLUE_iff]
    intro i
    have hsumC : ∑ d ∈ range (Fintype.card U),
        cellC g D a q αs βs Γs i d / cellCsum g D a q αs βs Γs i = 1 := by
      rw [← Finset.sum_div]
      exact div_self (hCs i).ne'
    refine ⟨?_, ?_, fun d' _ => ?_⟩
    · rw [E_mivSania_mul]
      have hz : D.E (fun _ : Ω => (0 : ℝ)) = 0 := by simp [FiniteDesign.E]
      simp only [expoInd_degExpo_mul_treatInd, if_true, Bool.false_eq_true, if_false, E_expoInd,
        hz, zero_div, sub_zero]
      have h2 : ∀ d, cellC g D a q αs βs Γs i d / cellCsum g D a q αs βs Γs i
          *
          (1 / (Fintype.card U : ℝ) * (prop D (degExpo g a) id i (true, d) / cellPr g D a i true d))
          = cellC g D a q αs βs Γs i d / cellCsum g D a q αs βs Γs i
          * (1 / (Fintype.card U : ℝ)) := by
        intro d
        have := cellC_mul_div_self (g := g) (D := D) (a := a) (q := q) (αs := αs) (βs := βs)
          (Γs := Γs) (i := i) (d := d) true
        simp only [cellPr] at this ⊢
        calc _ = cellC g D a q αs βs Γs i d * (prop D (degExpo g a) id i (true, d)
              / prop D (degExpo g a) id i (true, d)) / cellCsum g D a q αs βs Γs i
              * (1 / (Fintype.card U : ℝ)) := by ring
          _ = _ := by rw [this]
      rw [Finset.sum_congr rfl fun d _ => h2 d, ← Finset.sum_mul, hsumC, one_mul]
    · have := E_mivSania_mul (g := g) (D := D) (a := a) (q := q) (αs := αs) (βs := βs)
        (Γs := Γs) (fun _ => 1) i
      simp only [mul_one] at this
      rw [this]
      refine Finset.sum_eq_zero fun d _ => ?_
      simp only [E_expoInd]
      have h1 := cellC_mul_div_self (g := g) (D := D) (a := a) (q := q) (αs := αs) (βs := βs)
        (Γs := Γs) (i := i) (d := d) true
      have h0 := cellC_mul_div_self (g := g) (D := D) (a := a) (q := q) (αs := αs) (βs := βs)
        (Γs := Γs) (i := i) (d := d) false
      simp only [cellPr] at h1 h0 ⊢
      calc _ = (cellC g D a q αs βs Γs i d * (prop D (degExpo g a) id i (true, d)
              / prop D (degExpo g a) id i (true, d))
            - cellC g D a q αs βs Γs i d * (prop D (degExpo g a) id i (false, d)
              / prop D (degExpo g a) id i (false, d)))
            / cellCsum g D a q αs βs Γs i * (1 / (Fintype.card U : ℝ)) := by ring
        _ = 0 := by rw [h1, h0]; ring
    · rw [E_mivSania_mul]
      refine Finset.sum_eq_zero fun d _ => ?_
      simp only [expoInd_degExpo_mul_deg]
      by_cases hdd : d = d'
      · simp only [hdd, if_true, E_expoInd]
        have h1 := cellC_mul_div_self (g := g) (D := D) (a := a) (q := q) (αs := αs)
          (βs := βs) (Γs := Γs) (i := i) (d := d') true
        have h0 := cellC_mul_div_self (g := g) (D := D) (a := a) (q := q) (αs := αs)
          (βs := βs) (Γs := Γs) (i := i) (d := d') false
        simp only [cellPr] at h1 h0 ⊢
        calc _ = (cellC g D a q αs βs Γs i d' * (prop D (degExpo g a) id i (true, d')
                / prop D (degExpo g a) id i (true, d'))
              - cellC g D a q αs βs Γs i d' * (prop D (degExpo g a) id i (false, d')
                / prop D (degExpo g a) id i (false, d')))
              / cellCsum g D a q αs βs Γs i * (1 / (Fintype.card U : ℝ)) := by ring
          _ = 0 := by rw [h1, h0]; ring
      · simp [hdd, FiniteDesign.E]
  refine ⟨hLUE, fun w hw => ?_⟩
  -- the Lagrange certificate: a SANIA outcome equal to `σ w` on the support
  set F : U → Bool → ℕ → ℝ := fun i t d =>
    mivSaniaFun g D a q αs βs Γs i t d * cellVar q αs βs Γs i t d with hF
  set β' : U → ℝ := fun i => 1 / ((Fintype.card U : ℝ) * cellCsum g D a q αs βs Γs i)
  set G : U → ℕ → ℝ := fun i d =>
    if 0 < cellPr g D a i false d then F i false d else F i true d - β' i
  have hν : SANIA g (saniaOut g (fun i => G i 0) β' (fun i d => G i d - G i 0)) :=
    (sania_iff _).2 ⟨_, _, _, fun i => sub_self _, rfl⟩
  refine ivar_le_of_kkt D a q hq (saniaDraw g αs βs Γs)
    (fun s => (sania_iff _).2 ⟨_, _, _, hΓ0 s, rfl⟩) hLUE hw hν ?_
  intro ω hω i
  rw [crossMoment_of_uncorr a q _ _ ω (fun i j hij => hunc (a ω) i j hij) i, sq_saniaDraw]
  set t := a ω i with ht
  set d := g.tdeg (a ω) i with hd
  have hpos : ∀ t', a ω i = t' → 0 < cellPr g D a i t' d := fun t' h' =>
    prop_pos_of_mem g D a (lt_of_le_of_ne (D.p_nonneg ω) (Ne.symm hω)) (by
      simp [degExpo, h', hd])
  show F i t d = G i 0 + β' i * treatInd i (a ω) + (G i d - G i 0)
  have htr : treatInd i (a ω) = if t then 1 else 0 := by simp [treatInd, ht]
  rw [htr]
  cases hti : t
  · have h0 := hpos false (by rw [← ht, hti])
    simp only [G, if_pos h0, Bool.false_eq_true, if_false]; ring
  · have h1 := hpos true (by rw [← ht, hti])
    by_cases h0 : 0 < cellPr g D a i false d
    · simp only [G, if_pos h0, if_true]
      have key : cellC g D a q αs βs Γs i d * (cellVar q αs βs Γs i true d / cellPr g D a i true d
          + cellVar q αs βs Γs i false d / cellPr g D a i false d)
            / ((Fintype.card U : ℝ) * cellCsum g D a q αs βs Γs i)
          = 1 / ((Fintype.card U : ℝ) * cellCsum g D a q αs βs Γs i) := by
        rw [cellC_mul hσ h1 h0]
      simp only [F, mivSaniaFun, β', if_true, Bool.false_eq_true, if_false]
      linear_combination key
    · simp only [G, if_neg h0, if_true]; ring

end Thm62

/-! ### Proposition 6.5 and Theorem 6.1 part 2: the stratified difference in means -/

section StratNaive

variable (g : InNbhd U)

/-- The [number of units in cell `(t, d)`](goal) under [an assignment](hyp:z): `n_{t,d}`. -/
def cellCount (z : U → Bool) (t : Bool) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun j => z j = t ∧ g.tdeg z j = d)).card

/-- The paper's [`C_d(z) = 1{n_{0,d}, n_{1,d} > 0}(1/n_{0,d} + 1/n_{1,d})⁻¹`](goal). -/
noncomputable def snC (z : U → Bool) (d : ℕ) : ℝ :=
  if 0 < cellCount g z false d ∧ 0 < cellCount g z true d then
    ((cellCount g z false d : ℝ)⁻¹ + (cellCount g z true d : ℝ)⁻¹)⁻¹
  else 0

/-- [`∑_d C_d(z)`](goal). -/
noncomputable def snCsum (z : U → Bool) : ℝ := ∑ d ∈ range (Fintype.card U), snC g z d

/-- The [stratified difference-in-means weight](goal) (Proposition 6.5's display, labelled
`eq:strat_naive`):
`(C_{dᵢ}(z)/∑C(z)) (2zᵢ − 1)/n_{zᵢ,dᵢ}`. -/
noncomputable def stratNaive (z : U → Bool) (i : U) : ℝ :=
  snC g z (g.tdeg z i) / snCsum g z *
    ((if z i then 1 else -1) / (cellCount g z (z i) (g.tdeg z i) : ℝ))

/-- [Some treated degree occurs among both treated and control units](goal) (condition 2 of
Proposition 6.5). -/
def Balanced (z : U → Bool) : Prop :=
  ∃ d, 0 < cellCount g z false d ∧ 0 < cellCount g z true d

/-- Summing a cell function over units. -/
lemma sum_cells (z : U → Bool) (f : Bool → ℕ → ℝ) :
    ∑ i, f (z i) (g.tdeg z i)
      = ∑ d ∈ range (Fintype.card U),
          ((cellCount g z true d : ℝ) * f true d + (cellCount g z false d : ℝ) * f false d) := by
  have h1 : ∀ i, f (z i) (g.tdeg z i) = ∑ d ∈ range (Fintype.card U),
      ((if z i = true ∧ g.tdeg z i = d then f true d else 0)
        + (if z i = false ∧ g.tdeg z i = d then f false d else 0)) := by
    intro i
    rw [Finset.sum_eq_single (g.tdeg z i)]
    · cases z i <;> simp
    · intro d _ hne
      rw [if_neg (fun h => hne h.2.symm), if_neg (fun h => hne h.2.symm), add_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (g.tdeg_lt_card z i)) h
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rfl

lemma snC_nonneg (z : U → Bool) (d : ℕ) : 0 ≤ snC g z d := by
  unfold snC; split_ifs <;> positivity

lemma snCsum_pos {z : U → Bool} (hz : Balanced g z) : 0 < snCsum g z := by
  obtain ⟨d, h0, h1⟩ := hz
  have hd : d < Fintype.card U := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h0
    have := (Finset.mem_filter.mp hj).2.2
    exact this ▸ g.tdeg_lt_card z j
  refine Finset.sum_pos' (fun d _ => snC_nonneg g z d) ⟨d, Finset.mem_range.mpr hd, ?_⟩
  rw [snC, if_pos ⟨h0, h1⟩]
  positivity

/-- **Per-assignment identity.** On a balanced assignment, the stratified weights applied to any
cell function give `∑_d (C_d/∑C)(X(1,d) − X(0,d))`. -/
lemma sum_stratNaive_mul {z : U → Bool} (X : Bool → ℕ → ℝ) :
    ∑ i, stratNaive g z i * X (z i) (g.tdeg z i)
      = ∑ d ∈ range (Fintype.card U), snC g z d / snCsum g z * (X true d - X false d) := by
  refine Eq.trans (sum_cells g z (fun t d => snC g z d / snCsum g z *
    ((if t then 1 else -1) / (cellCount g z t d : ℝ)) * X t d)) ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hC : snC g z d = 0
  · simp [hC]
  · have hpos : 0 < cellCount g z false d ∧ 0 < cellCount g z true d := by
      by_contra h; exact hC (by simp only [snC, if_neg h])
    have h0 : (cellCount g z false d : ℝ) ≠ 0 := by exact_mod_cast hpos.1.ne'
    have h1 : (cellCount g z true d : ℝ) ≠ 0 := by exact_mod_cast hpos.2.ne'
    simp only [if_true, Bool.false_eq_true, if_false]
    field_simp
    ring

lemma sum_snC_div {z : U → Bool} (hz : Balanced g z) :
    ∑ d ∈ range (Fintype.card U), snC g z d / snCsum g z = 1 := by
  rw [← Finset.sum_div]; exact div_self (snCsum_pos g hz).ne'

/-- **Exactness under constant parameters.** On a [balanced assignment](hyp:hz), if every unit
has the same parameters `α`, `β`, `Γ`, [the stratified difference in means equals `β`](goal). -/
theorem stratNaive_exact {z : U → Bool} (hz : Balanced g z) (α β : ℝ) (Γ : ℕ → ℝ) :
    ∑ i, stratNaive g z i * (α + β * treatInd i z + Γ (g.tdeg z i)) = β := by
  have := sum_stratNaive_mul g (z := z) (fun t d => α + β * (if t then 1 else 0) + Γ d)
  simp only [if_true, Bool.false_eq_true, if_false] at this
  have e : ∀ i, α + β * treatInd i z + Γ (g.tdeg z i)
      = α + β * (if z i then 1 else 0) + Γ (g.tdeg z i) := fun i => rfl
  simp only [e, this]
  rw [Finset.sum_congr rfl fun d _ => show snC g z d / snCsum g z
      * (α + β * 1 + Γ d - (α + β * 0 + Γ d)) = snC g z d / snCsum g z * β by ring,
    ← Finset.sum_mul, sum_snC_div g hz, one_mul]

/-- A [graph automorphism](goal): `σ j ∈ N (σ i) ↔ j ∈ N i`. -/
def IsAut (σ : Equiv.Perm U) : Prop := ∀ i j, σ j ∈ g.N (σ i) ↔ j ∈ g.N i

/-- A [vertex-transitive network](goal): every unit can be mapped to every other by an
automorphism. -/
def VertexTransitive : Prop := ∀ i j, ∃ σ, IsAut g σ ∧ σ i = j

variable {g}

omit [Fintype U] in
lemma tdeg_aut {σ : Equiv.Perm U} (hσ : IsAut g σ) (z : U → Bool) (i : U) :
    g.tdeg (z ∘ σ.symm) (σ i) = g.tdeg z i := by
  unfold InNbhd.tdeg
  symm
  refine Finset.card_bij (fun j _ => σ j) (fun j hj => ?_) (fun _ _ _ _ h => σ.injective h)
    (fun k hk => ⟨σ.symm k, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Function.comp_apply, Equiv.symm_apply_apply] at hj ⊢
    exact ⟨(hσ i j).2 hj.1, hj.2⟩
  · simp only [Finset.mem_filter, Function.comp_apply] at hk ⊢
    exact ⟨(hσ i _).1 (by simpa using hk.1), hk.2⟩

lemma cellCount_aut {σ : Equiv.Perm U} (hσ : IsAut g σ) (z : U → Bool) (t : Bool) (d : ℕ) :
    cellCount g (z ∘ σ.symm) t d = cellCount g z t d := by
  unfold cellCount
  symm
  refine Finset.card_bij (fun j _ => σ j) (fun j hj => ?_) (fun _ _ _ _ h => σ.injective h)
    (fun k hk => ⟨σ.symm k, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.symm_apply_apply, tdeg_aut hσ] at hj ⊢
    exact hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    have := tdeg_aut hσ z (σ.symm k)
    simp only [Equiv.apply_symm_apply] at this
    rw [← this]; exact hk

lemma stratNaive_aut {σ : Equiv.Perm U} (hσ : IsAut g σ) (z : U → Bool) (i : U) :
    stratNaive g (z ∘ σ.symm) (σ i) = stratNaive g z i := by
  have hC : ∀ d, snC g (z ∘ σ.symm) d = snC g z d := fun d => by
    simp only [snC, cellCount_aut hσ]
  simp only [stratNaive, snCsum, hC, tdeg_aut hσ, cellCount_aut hσ, Function.comp_apply,
    Equiv.symm_apply_apply]

/-- Averaging over automorphisms: under a vertex-transitive network and an invariant design, a
unit-indexed functional that is equivariant under automorphisms has the same expectation for
every unit. -/
lemma E_unit_eq (hvt : VertexTransitive g) (D : FiniteDesign (U → Bool))
    (hD : ∀ σ, IsAut g σ → ∀ z, D.p (z ∘ σ.symm) = D.p z) (F : (U → Bool) → U → ℝ)
    (hF : ∀ σ, IsAut g σ → ∀ z i, F (z ∘ σ.symm) (σ i) = F z i) (i j : U) :
    D.E (fun z => F z j) = D.E (fun z => F z i) := by
  obtain ⟨σ, hσ, rfl⟩ := hvt i j
  unfold FiniteDesign.E
  let e : (U → Bool) ≃ (U → Bool) := σ.arrowCongr (Equiv.refl Bool)
  have he : ∀ z, e z = z ∘ σ.symm := fun z => rfl
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun z _ => by
    rw [he, hD σ hσ z]; exact congrArg (D.p z * ·) (hF σ hσ z i)

omit [Fintype U] in
lemma IsAut.trans {σ ρ : Equiv.Perm U} (hσ : IsAut g σ) (hρ : IsAut g ρ) :
    IsAut g (σ.trans ρ) := fun i j => (hρ (σ i) (σ j)).trans (hσ i j)

omit [Fintype U] in
lemma IsAut.symm {σ : Equiv.Perm U} (hσ : IsAut g σ) : IsAut g σ.symm := fun i j => by
  simpa using (hσ (σ.symm i) (σ.symm j)).symm

omit [Fintype U] in
/-- **Lemma B.4.** On a [vertex-transitive network](hyp:hvt), [as many automorphisms map `i` to
`j` as map `i` to `k`](goal). -/
theorem card_aut_map_eq (hvt : VertexTransitive g) (i j k : U) :
    Nat.card {σ : Equiv.Perm U // IsAut g σ ∧ σ i = j}
      = Nat.card {σ : Equiv.Perm U // IsAut g σ ∧ σ i = k} := by
  obtain ⟨ρ, hρ, hjk⟩ := hvt j k
  refine Nat.card_congr
    { toFun := fun σ => ⟨σ.1.trans ρ, σ.2.1.trans hρ, by simp [σ.2.2, hjk]⟩
      invFun := fun σ => ⟨σ.1.trans ρ.symm, σ.2.1.trans hρ.symm, by simp [σ.2.2, ← hjk]⟩
      left_inv := fun σ => by ext; simp
      right_inv := fun σ => by ext; simp }

/-- **Lemma B.5.** On a [vertex-transitive network](hyp:hvt), with [a design invariant under
automorphisms](hyp:hD) and [supported on the orbit of one assignment `z₀`](hyp:horb), [unit `i`
has own treatment `t` and treated degree `d` with probability `n_{t,d}(z₀) / n`](goal). -/
theorem Pr_cell_eq_cellCount_div (hvt : VertexTransitive g) (D : FiniteDesign (U → Bool))
    (hD : ∀ σ, IsAut g σ → ∀ z, D.p (z ∘ σ.symm) = D.p z) (z₀ : U → Bool)
    (horb : ∀ z, D.p z ≠ 0 → ∃ σ, IsAut g σ ∧ z = z₀ ∘ σ.symm) (i : U) (t : Bool) (d : ℕ) :
    D.Pr (fun z => z i = t ∧ g.tdeg z i = d)
      = (cellCount g z₀ t d : ℝ) / (Fintype.card U : ℝ) := by
  have hU : (0 : ℝ) < Fintype.card U := card_pos_of i
  let F : (U → Bool) → U → ℝ := fun z j => if z j = t ∧ g.tdeg z j = d then 1 else 0
  have heq := E_unit_eq hvt D hD F
    (fun σ hσ z j => by simp only [F, tdeg_aut hσ, Function.comp_apply, Equiv.symm_apply_apply]) i
  have hcount : ∀ z, ∑ j, F z j = (cellCount g z t d : ℝ) := fun z => by
    simp [F, cellCount, Finset.sum_boole]
  have hsum : (Fintype.card U : ℝ) * D.E (fun z => F z i) = (cellCount g z₀ t d : ℝ) := by
    calc (Fintype.card U : ℝ) * D.E (fun z => F z i) = D.E (fun z => ∑ j, F z j) := by
          rw [FiniteDesign.E_sum, Finset.sum_congr rfl fun j _ => heq j, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
      _ = D.E (fun _ => (cellCount g z₀ t d : ℝ)) :=
          E_congr_supp D fun z hz => by
            obtain ⟨σ, hσ, rfl⟩ := horb z hz
            rw [hcount, cellCount_aut hσ]
      _ = _ := by simp [FiniteDesign.E, ← Finset.sum_mul, D.p_sum]
  rw [eq_div_iff hU.ne', mul_comm, ← hsum]
  rfl

/-- **Proposition 6.5 (unbiasedness).** On a [vertex-transitive network](hyp:hvt), with [a design
invariant under automorphisms](hyp:hD) and [supported on balanced assignments](hyp:hbal), [the
stratified difference in means is an LUE of `β̄` under SANIA](goal) (with no constant-effect
assumption). -/
theorem stratNaive_isLUE (hvt : VertexTransitive g) (D : FiniteDesign (U → Bool))
    (hD : ∀ σ, IsAut g σ → ∀ z, D.p (z ∘ σ.symm) = D.p z)
    (hbal : ∀ z, D.p z ≠ 0 → Balanced g z) :
    IsLUE D id (SANIA g) dirEffect (stratNaive g) := by
  rw [sania_isLUE_iff]
  -- every unit's moment is the average moment
  have avg : ∀ (X : Bool → ℕ → ℝ) i, D.E (fun z => stratNaive g z i * X (z i) (g.tdeg z i))
      = (1 / (Fintype.card U : ℝ)) * D.E (fun z => ∑ d ∈ range (Fintype.card U),
          snC g z d / snCsum g z * (X true d - X false d)) := by
    intro X i
    have hU : (0 : ℝ) < Fintype.card U := card_pos_of i
    have heq := E_unit_eq hvt D hD (fun z i => stratNaive g z i * X (z i) (g.tdeg z i))
      (fun σ hσ z i => by
        simp only [stratNaive_aut hσ, tdeg_aut hσ, Function.comp_apply, Equiv.symm_apply_apply])
      i
    have hsum : D.E (fun z => ∑ j, stratNaive g z j * X (z j) (g.tdeg z j))
        = (Fintype.card U : ℝ) * D.E (fun z => stratNaive g z i * X (z i) (g.tdeg z i)) := by
      rw [FiniteDesign.E_sum, Finset.sum_congr rfl fun j _ => heq j, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rw [D.E_congr fun z => (sum_stratNaive_mul g X).symm, hsum]
    field_simp
  intro i
  refine ⟨?_, ?_, fun d' _ => ?_⟩
  · have := avg (fun t _ => if t then 1 else 0) i
    simp only [if_true, Bool.false_eq_true, if_false, sub_zero, mul_one] at this
    rw [show (fun z => stratNaive g z i * treatInd i (id z))
        = fun z => stratNaive g z i * (if z i then 1 else 0) from rfl, this,
      E_congr_supp D (Y := fun _ => 1) fun z hz => sum_snC_div g (hbal z hz)]
    simp [FiniteDesign.E, D.p_sum]
  · have := avg (fun _ _ => 1) i
    simp only [sub_self, mul_zero, Finset.sum_const_zero, mul_one] at this
    rw [this]; simp [FiniteDesign.E]
  · have := avg (fun _ d => if d = d' then 1 else 0) i
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at this
    rw [show (fun z => stratNaive g z i * (if g.tdeg (id z) i = d' then 1 else 0))
        = fun z => stratNaive g z i * (fun _ d => if d = d' then (1 : ℝ) else 0) (z i)
          (g.tdeg z i) from rfl, this]
    simp [FiniteDesign.E]

/-- **Proposition 6.5 (zero integrated variance).** For [a design supported on balanced
assignments](hyp:hbal) and [every nonnegative weighting](hyp:hq) of SANIA outcomes whose
parameters [`αc`, `βc`, `Γc`](hyp:αc,βc,Γc) are equal across units, [the stratified difference in
means has zero integrated variance, so no weights do better](goal). Unbiasedness needs more
(`stratNaive_isLUE`); the two are combined in `SussmanAiroldi.stratNaive_isLUE_isMIV`. -/
theorem stratNaive_isMIV {S : Type*} [Fintype S] (D : FiniteDesign (U → Bool))
    (hbal : ∀ z, D.p z ≠ 0 → Balanced g z) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (αc βc : S → ℝ) (Γc : S → ℕ → ℝ) (w : (U → Bool) → U → ℝ) :
    ivar D id q (fun s => saniaOut g (fun _ => αc s) (fun _ => βc s) (fun _ => Γc s)) dirEffect
        (stratNaive g) = 0 ∧
    ivar D id q (fun s => saniaOut g (fun _ => αc s) (fun _ => βc s) (fun _ => Γc s)) dirEffect
        (stratNaive g) ≤
      ivar D id q (fun s => saniaOut g (fun _ => αc s) (fun _ => βc s) (fun _ => Γc s)) dirEffect
        w := by
  have h0 : ivar D id q (fun s => saniaOut g (fun _ => αc s) (fun _ => βc s) (fun _ => Γc s))
      dirEffect (stratNaive g) = 0 := by
    unfold ivar
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [E_congr_supp D (Y := fun _ => 0) fun z hz => ?_]
    · simp [FiniteDesign.E]
    · have hb := hbal z hz
      obtain ⟨d, hd, _⟩ := id hb
      obtain ⟨j, _⟩ := Finset.card_pos.mp hd
      have hn : (Fintype.card U : ℝ) ≠ 0 := (card_pos_of j).ne'
      rw [dirEffect_saniaOut]
      simp only [linEst, id, saniaOut]
      rw [stratNaive_exact g hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
  exact ⟨h0, h0 ▸ ivar_nonneg D id q hq _ dirEffect w⟩

end StratNaive

/-! ### Theorem 6.1 part 2: the difference in means under SUTVA -/

section DiffMeans

omit [Fintype U] in
lemma tdeg_empty (z : U → Bool) (i : U) : (InNbhd.empty : InNbhd U).tdeg z i = 0 := by
  simp [InNbhd.tdeg, InNbhd.empty]

lemma cellCount_empty (z : U → Bool) (t : Bool) (d : ℕ) :
    cellCount InNbhd.empty z t d = if d = 0 then (univ.filter fun j => z j = t).card else 0 := by
  unfold cellCount
  split_ifs with hd
  · subst hd; simp [tdeg_empty]
  · simp [tdeg_empty, Ne.symm hd]

omit [DecidableEq U] in
lemma sum_treatInd_eq (z : U → Bool) :
    ∑ j, treatInd j z = ((univ.filter fun j => z j = true).card : ℝ) := by
  simp [treatInd, Finset.sum_boole]

omit [DecidableEq U] in
lemma card_sub_sum_treatInd (z : U → Bool) :
    (Fintype.card U : ℝ) - ∑ j, treatInd j z = ((univ.filter fun j => z j = false).card : ℝ) := by
  rw [show (Fintype.card U : ℝ) = ∑ _j : U, (1 : ℝ) by simp, ← Finset.sum_sub_distrib,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : z j <;> simp [treatInd, h]

/-- The [difference-in-means weights](goal) (the paper's naive estimator, the display labelled
`eq:est_naive`): `zᵢ/∑ⱼ zⱼ − (1 − zᵢ)/(n − ∑ⱼ zⱼ)`. -/
noncomputable def dimW (z : U → Bool) (i : U) : ℝ :=
  treatInd i z / ∑ j, treatInd j z
    - (1 - treatInd i z) / ((Fintype.card U : ℝ) - ∑ j, treatInd j z)

/-- [On the empty network the stratified difference in means is the difference in means](goal)
at every [balanced](hyp:hz) assignment. -/
lemma stratNaive_empty {z : U → Bool} (hz : Balanced InNbhd.empty z) (i : U) :
    stratNaive InNbhd.empty z i = dimW z i := by
  obtain ⟨d, h0, h1⟩ := hz
  have hd : d = 0 := by
    by_contra h; simp [cellCount_empty, h] at h0
  subst hd
  have hn : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨i⟩
  have hsum : snCsum InNbhd.empty z = snC InNbhd.empty z 0 := by
    unfold snCsum
    refine Finset.sum_eq_single 0 (fun d _ hd => by simp [snC, cellCount_empty, hd])
      (fun h => absurd (Finset.mem_range.mpr hn) h)
  have hC : snC InNbhd.empty z 0 ≠ 0 := by
    rw [snC, if_pos ⟨h0, h1⟩]; positivity
  simp only [cellCount_empty, if_true] at h0 h1
  have h0' : ((univ.filter fun j => z j = false).card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1' : ((univ.filter fun j => z j = true).card : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  rw [stratNaive, tdeg_empty, hsum, div_self hC, one_mul, cellCount_empty, if_pos rfl, dimW,
    card_sub_sum_treatInd, sum_treatInd_eq]
  cases hzi : z i
  · simp [treatInd, hzi]; ring
  · simp [treatInd, hzi]

omit [Fintype U] in
lemma isAut_empty (σ : Equiv.Perm U) : IsAut InNbhd.empty σ := by
  simp [IsAut, InNbhd.empty]

omit [Fintype U] in
lemma vertexTransitive_empty : VertexTransitive (InNbhd.empty : InNbhd U) :=
  fun i j => ⟨Equiv.swap i j, isAut_empty _, Equiv.swap_apply_left i j⟩

/-- The [constant-parameter SUTVA prior draws](goal) `Yᵢ(z) = αₛ + βₛ zᵢ`. -/
noncomputable def constY {S : Type*} (αc βc : S → ℝ) : S → U → (U → Bool) → ℝ :=
  fun s i z => αc s + βc s * treatInd i z

/-- Under SUTVA, [constraints C1 and C2 make a linear estimator unbiased for `β̄`](goal) (the
empty-network case of `sania_isLUE_iff`, where C3′ is vacuous). -/
theorem sutva_isLUE_of (D : FiniteDesign Ω) (a : Ω → U → Bool) (w : Ω → U → ℝ)
    (h1 : ∀ i, D.E (fun ω => w ω i * treatInd i (a ω)) = 1 / (Fintype.card U : ℝ))
    (h2 : ∀ i, D.E (fun ω => w ω i) = 0) : IsLUE D a SUTVA dirEffect w := by
  intro μ hμ
  refine (sania_isLUE_iff InNbhd.empty D a w).2 (fun i => ⟨h1 i, h2 i, fun d hd => ?_⟩) μ
    (sutva_sanasia hμ).sania
  have : d ≠ 0 := by omega
  simp [tdeg_empty, Ne.symm this, FiniteDesign.E]

/-- **Theorem 6.1, part 2.** Under SUTVA, for [a design invariant under relabeling the
units](hyp:hsym) whose [support excludes the all-control and all-treated assignments](hyp:hsupp),
[the difference in means is an LUE of `β̄`](goal), and for [every nonnegative weighting](hyp:hq)
of SUTVA outcomes whose parameters [`αc`, `βc`](hyp:αc,βc) are constant across units, [its
integrated variance is zero, so no LUE has smaller integrated variance](goal). The paper derives
this from Proposition 6.5 on the empty network, as here. It says "the" MIV LUE, but the MIV LUE
need not be unique (`miv_not_unique`). -/
theorem dim_isMIV_sutva (D : FiniteDesign (U → Bool))
    (hsym : ∀ (σ : Equiv.Perm U) z, D.p (z ∘ σ) = D.p z)
    (hsupp : ∀ z, D.p z ≠ 0 → (∃ i, z i = true) ∧ ∃ i, z i = false)
    {S : Type*} [Fintype S] (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (αc βc : S → ℝ) :
    IsLUE D id SUTVA dirEffect dimW ∧
      ivar D id q (constY αc βc) dirEffect dimW = 0 ∧
      ∀ w, IsLUE D id SUTVA dirEffect w →
        ivar D id q (constY αc βc) dirEffect dimW ≤ ivar D id q (constY αc βc) dirEffect w := by
  have hbal : ∀ z, D.p z ≠ 0 → Balanced InNbhd.empty z := fun z hz => by
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hsupp z hz
    refine ⟨0, ?_, ?_⟩ <;> rw [cellCount_empty, if_pos rfl] <;>
      exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩⟩
  have hlin : ∀ μ, ∀ z, D.p z ≠ 0 →
      linEst id dimW μ z = linEst id (stratNaive InNbhd.empty) μ z := fun μ z hz => by
    simp only [linEst, stratNaive_empty (hbal z hz)]
  have hLUE := stratNaive_isLUE vertexTransitive_empty D (fun σ _ z => hsym σ.symm z) hbal
  have hY : constY αc βc = fun s => saniaOut (InNbhd.empty : InNbhd U) (fun _ => αc s)
    (fun _ => βc s)
      (fun _ => (fun _ _ => (0 : ℝ)) s) := by
    funext s i z; simp [constY, saniaOut]
  have hiv : ivar D id q (constY αc βc) dirEffect dimW
      = ivar D id q (constY αc βc) dirEffect (stratNaive InNbhd.empty) := by
    unfold ivar
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [E_congr_supp D fun z hz => by rw [hlin _ z hz]]
  have h0 : ivar D id q (constY αc βc) dirEffect dimW = 0 := by
    rw [hiv, hY]
    exact (stratNaive_isMIV D hbal q hq αc βc (fun _ _ => 0) dimW).1
  refine ⟨fun μ hμ => ?_, h0, fun w _ => h0 ▸ ivar_nonneg D id q hq _ dirEffect w⟩
  rw [E_congr_supp D fun z hz => hlin μ z hz]
  exact hLUE μ (sutva_sanasia hμ).sania

end DiffMeans

/-! ### The MIV LUE is not unique -/

section NotUnique

/-- The [three assignments that treat exactly one of three units](goal): `e₀, e₁, e₂`. -/
def e3Alloc : Fin 3 → Fin 3 → Bool := fun k i => decide (i = k)

/-- The [uniform design on `e₀, e₁, e₂`](goal). It is invariant under relabeling the units and
excludes the all-control and all-treated assignments, so Theorem 6.1 part 2 applies. -/
noncomputable def e3D : FiniteDesign (Fin 3) where
  p := fun _ => 1 / 3
  p_nonneg := fun _ => by norm_num
  p_sum := by simp

/-- The [difference-in-means weights](goal) on `e₀, e₁, e₂`: `1` for the treated unit, `−1/2`
for the two controls. -/
noncomputable def e3W₁ : Fin 3 → Fin 3 → ℝ := fun k i => if i = k then 1 else -1 / 2

/-- A [second weight table](goal): `e3W₁` plus `+1` on unit `k + 1` and `−1` on unit `k + 2`
(indices mod 3) at assignment `eₖ`. -/
noncomputable def e3W₂ : Fin 3 → Fin 3 → ℝ := fun k i =>
  e3W₁ k i + if i = k then 0 else if i = k + 1 then 1 else -1

lemma e3_E (f : Fin 3 → ℝ) : e3D.E f = (f 0 + f 1 + f 2) / 3 := by
  simp [FiniteDesign.E, e3D, Fin.sum_univ_three]; ring

/-- **The MIV LUE is not unique** (Theorem 6.1 part 2 and Proposition 6.5 say "the"). On three
units with the design uniform on `e₀, e₁, e₂`, [two different weight tables, one of them the
difference in means, are both LUEs of `β̄` under SUTVA with zero integrated variance](goal) for
[every nonnegative weighting](hyp:hq) of constant-parameter outcomes [`αc`, `βc`](hyp:αc,βc), so
both are MIV LUEs. -/
theorem miv_not_unique {S : Type*} [Fintype S] (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (αc βc : S → ℝ) :
    e3W₁ ≠ e3W₂ ∧ (∀ k, e3W₁ k = dimW (e3Alloc k)) ∧
      IsLUE e3D e3Alloc SUTVA dirEffect e3W₁ ∧ IsLUE e3D e3Alloc SUTVA dirEffect e3W₂ ∧
      ivar e3D e3Alloc q (constY αc βc) dirEffect e3W₁ = 0 ∧
      ivar e3D e3Alloc q (constY αc βc) dirEffect e3W₂ = 0 ∧
      ∀ w, ivar e3D e3Alloc q (constY αc βc) dirEffect e3W₁
          ≤ ivar e3D e3Alloc q (constY αc βc) dirEffect w ∧
        ivar e3D e3Alloc q (constY αc βc) dirEffect e3W₂
          ≤ ivar e3D e3Alloc q (constY αc βc) dirEffect w := by
  have hne : e3W₁ ≠ e3W₂ := fun h => by
    have := congrFun (congrFun h 0) 1
    simp [e3W₁, e3W₂] at this
  have hdim : ∀ k, e3W₁ k = dimW (e3Alloc k) := fun k => by
    funext i
    fin_cases k <;> fin_cases i <;>
      simp [e3W₁, dimW, e3Alloc, treatInd] <;> norm_num
  have hL1 : IsLUE e3D e3Alloc SUTVA dirEffect e3W₁ := by
    refine sutva_isLUE_of _ _ _ (fun i => ?_) (fun i => ?_) <;> rw [e3_E] <;>
      fin_cases i <;> simp [e3W₁, e3Alloc, treatInd] <;> norm_num
  have hL2 : IsLUE e3D e3Alloc SUTVA dirEffect e3W₂ := by
    refine sutva_isLUE_of _ _ _ (fun i => ?_) (fun i => ?_) <;> rw [e3_E] <;>
      fin_cases i <;> simp [e3W₂, e3W₁, e3Alloc, treatInd] <;> norm_num
  have hdir : ∀ s, dirEffect (constY (U := Fin 3) αc βc s) = βc s := fun s => by
    simp [dirEffect, constY, treatInd, unitAlloc]
  have hzero : ∀ W : Fin 3 → Fin 3 → ℝ, (∀ k, ∑ i, W k i = 0) → (∀ k, W k k = 1) →
      ivar e3D e3Alloc q (constY αc βc) dirEffect W = 0 := fun W hs hd => by
    unfold ivar
    refine Finset.sum_eq_zero fun s _ => ?_
    have : ∀ k, linEst e3Alloc W (constY αc βc s) k - dirEffect (constY αc βc s) = 0 :=
      fun k => by
        rw [hdir]
        have hk : ∀ i, W k i * constY αc βc s i (e3Alloc k)
            = αc s * W k i + βc s * (if i = k then W k i else 0) := fun i => by
          by_cases h : i = k <;> simp [constY, e3Alloc, treatInd, h] <;> ring
        simp only [linEst, hk, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, hd]
        ring
    simp [this, FiniteDesign.E]
  have h1 : ivar e3D e3Alloc q (constY αc βc) dirEffect e3W₁ = 0 :=
    hzero _ (fun k => by fin_cases k <;> simp [e3W₁, Fin.sum_univ_three] <;> norm_num)
      (fun k => by simp [e3W₁])
  have h2 : ivar e3D e3Alloc q (constY αc βc) dirEffect e3W₂ = 0 :=
    hzero _ (fun k => by fin_cases k <;> simp [e3W₂, e3W₁, Fin.sum_univ_three] <;> norm_num)
      (fun k => by simp [e3W₂, e3W₁])
  exact ⟨hne, hdim, hL1, hL2, h1, h2, fun w =>
    ⟨h1 ▸ ivar_nonneg _ _ q hq _ _ w, h2 ▸ ivar_nonneg _ _ q hq _ _ w⟩⟩

end NotUnique


end ExperimentLib
