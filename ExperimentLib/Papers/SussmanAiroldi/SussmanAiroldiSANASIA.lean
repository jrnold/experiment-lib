/-
M20: Sussman & Airoldi (arXiv:1702.03578), Appendix C (Theorem C.1, `thm:mivlueSANASIA`): the
MIV LUE under SANASIA. See `../docs/notes/sussman-airoldi-proof-check.md`.

The paper's prior: `αᵢ`, `βᵢ` uncorrelated across units with second moments `σ_{α,i}`, `σ_{β,i}`, and
one interference effect `γ` (second moment `σ_γ`) uncorrelated with them. `sanasiaPriorQ`,
`sanasiaPriorY` realize it as a finite weighting of SANASIA outcomes.

* `sanasiaPrior_ivar` (the correct integrated MSE, any weights):
  `∑_z p(z)[∑ᵢ (σ_{α,i} wᵢ² + σ_{β,i}(wᵢzᵢ − 1/n)²) + σ_γ (∑ᵢ wᵢ dᵢᶻ)²]`. The paper writes the
  interference term as `σ_γ ∑ᵢ wᵢ² dᵢᶻ ∑ⱼ dⱼᶻ`, which is only an upper bound
  (Cauchy–Schwarz); its "MIV LUE" minimizes that surrogate.
* `sanasiaPrior_crossMoment`: the Lagrange condition of the true problem, so
  `ivar_le_of_kkt` gives the corrected Theorem C.1 (`sanasia_isMIV_of_kkt`).
* Example 5.7 (`tt_no_lue_sania`): on the triangle plus tail, no LUE exists under SANIA for any
  design supported on assignments with exactly two treated.
* Counterexample (triangle plus tail, four equally likely assignments, all second moments one):
  `tt_wStar_isLUE`, `tt_wStar_isMIV`, `tt_wStar_unique`, and `tt_paper_form_not_MIV`: no weights
  of the form of Theorem C.1, `wᵢ(z) = (Aᵢ + Bᵢ zᵢ + R dᵢᶻ)/σᵢ(z)` with the paper's
  `σᵢ(z) = σ_α + σ_β zᵢ + σ_γ dᵢᶻ ∑ⱼ dⱼᶻ`, is the MIV LUE, whatever the constants; any such LUE
  has strictly larger integrated variance. (Separately, the printed `Q` has a sign error, so the
  printed weights are not even unbiased; see the note and the Python test.)
-/
module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiSANIA
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U Ω : Type*} [Fintype U] [DecidableEq U] [Fintype Ω]

section Prior

variable (g : InNbhd U)

/-- The [weights of the paper's SANASIA prior](goal): `σ_{α,i}` on the `αᵢ` draws, `σ_{β,i}` on
the `βᵢ` draws, `σ_γ` on the `γ` draw. -/
def sanasiaPriorQ (σα σβ : U → ℝ) (σγ : ℝ) : U ⊕ U ⊕ Unit → ℝ
  | Sum.inl i => σα i
  | Sum.inr (Sum.inl i) => σβ i
  | Sum.inr (Sum.inr _) => σγ

/-- The [draws of the paper's SANASIA prior](goal): unit `k`'s baseline, unit `k`'s direct effect,
and the common interference effect, each set to one. -/
noncomputable def sanasiaPriorY : U ⊕ U ⊕ Unit → U → (U → Bool) → ℝ
  | Sum.inl k => sanasiaOut g (fun j => if j = k then 1 else 0) (fun _ => 0) (fun _ => 0)
  | Sum.inr (Sum.inl k) => sanasiaOut g (fun _ => 0) (fun j => if j = k then 1 else 0)
      (fun _ => 0)
  | Sum.inr (Sum.inr _) => sanasiaOut g (fun _ => 0) (fun _ => 0) (fun _ => 1)

omit [Fintype U] in
lemma sanasiaPriorY_mem (s : U ⊕ U ⊕ Unit) : SANASIA g (sanasiaPriorY g s) := by
  rcases s with k | k | _ <;>
    exact (sanasia_iff _).2 ⟨_, _, _, fun _ _ _ => rfl, rfl⟩

omit [Fintype U] [DecidableEq U] in
lemma treatInd_sq' (i : U) (z : U → Bool) : treatInd i z * treatInd i z = treatInd i z := by
  unfold treatInd; split_ifs <;> simp

/-- [Second moments of the paper's prior](goal):
`E[Yᵢ(z) Yⱼ(z)] = 1{i = j}(σ_{α,i} + σ_{β,i} zᵢ) + σ_γ dᵢᶻ dⱼᶻ`. -/
lemma sanasiaPrior_secondMoment (σα σβ : U → ℝ) (σγ : ℝ) (z : U → Bool) (i j : U) :
    ∑ s, sanasiaPriorQ σα σβ σγ s * sanasiaPriorY g s i z * sanasiaPriorY g s j z
      = (if i = j then σα i + σβ i * treatInd i z else 0)
        + σγ * g.tdeg z i * g.tdeg z j := by
  simp only [Fintype.sum_sum_type, sanasiaPriorQ, sanasiaPriorY, sanasiaOut,
    Finset.univ_unique, Finset.sum_singleton]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, zero_mul, add_zero, zero_add]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp),
      Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp only [if_true, one_mul]
    linear_combination σβ i * treatInd_sq' i z
  · simp only [if_neg hij, zero_mul, add_zero, zero_add]
    rw [Finset.sum_eq_zero fun k _ => by by_cases h1 : i = k <;> by_cases h2 : j = k <;>
        simp_all,
      Finset.sum_eq_zero fun k _ => by by_cases h1 : i = k <;> by_cases h2 : j = k <;>
        simp_all]
    ring

omit [Fintype Ω] in
/-- [The Lagrange cross moment of the paper's prior](goal):
`(σ_{α,i} + σ_{β,i} zᵢ) wᵢ + σ_γ dᵢᶻ ∑ⱼ dⱼᶻ wⱼ`. -/
lemma sanasiaPrior_crossMoment (σα σβ : U → ℝ) (σγ : ℝ) (a : Ω → U → Bool)
    (w : Ω → U → ℝ) (ω : Ω) (i : U) :
    ∑ s, sanasiaPriorQ σα σβ σγ s * sanasiaPriorY g s i (a ω)
        * linEst a w (sanasiaPriorY g s) ω
      = (σα i + σβ i * treatInd i (a ω)) * w ω i
        + σγ * g.tdeg (a ω) i * ∑ j, g.tdeg (a ω) j * w ω j := by
  simp only [linEst, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ s, sanasiaPriorQ σα σβ σγ s * sanasiaPriorY g s i (a ω)
      * (w ω j * sanasiaPriorY g s j (a ω))
      = w ω j * ((if i = j then σα i + σβ i * treatInd i (a ω) else 0)
        + σγ * g.tdeg (a ω) i * g.tdeg (a ω) j) := by
    intro j
    rw [← sanasiaPrior_secondMoment g σα σβ σγ (a ω) i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [this, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- **The integrated MSE under the paper's SANASIA prior** (for any weights):
[`∑_z p(z)[∑ᵢ (σ_{α,i} wᵢ² + σ_{β,i}(wᵢ zᵢ − 1/n)²) + σ_γ(∑ᵢ wᵢ dᵢᶻ)²]`](goal). The interference
enters through `(∑ᵢ wᵢ dᵢᶻ)²`, not `∑ᵢ wᵢ² dᵢᶻ ∑ⱼ dⱼᶻ` as in Appendix C. -/
theorem sanasiaPrior_ivar (σα σβ : U → ℝ) (σγ : ℝ) (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (w : Ω → U → ℝ) :
    ivar D a (sanasiaPriorQ σα σβ σγ) (sanasiaPriorY g) dirEffect w
      = D.E (fun ω => ∑ i, (σα i * w ω i ^ 2
          + σβ i * (w ω i * treatInd i (a ω) - 1 / (Fintype.card U : ℝ)) ^ 2)
          + σγ * (∑ i, w ω i * g.tdeg (a ω) i) ^ 2) := by
  unfold ivar
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, sanasiaPriorQ]
  have hα : ∀ k ω, linEst a w (sanasiaPriorY g (Sum.inl k)) ω = w ω k := by
    intro k ω
    simp only [linEst, sanasiaPriorY, sanasiaOut, zero_mul, add_zero]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp
  have hβ : ∀ k ω, linEst a w (sanasiaPriorY g (Sum.inr (Sum.inl k))) ω
      = w ω k * treatInd k (a ω) := by
    intro k ω
    simp only [linEst, sanasiaPriorY, sanasiaOut, zero_mul, add_zero, zero_add]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp
  have hγ : ∀ ω, linEst a w (sanasiaPriorY g (Sum.inr (Sum.inr ()))) ω
      = ∑ i, w ω i * g.tdeg (a ω) i := by
    intro ω; simp [linEst, sanasiaPriorY, sanasiaOut]
  have τα : ∀ k, dirEffect (sanasiaPriorY g (Sum.inl k)) = 0 := fun k => by
    simp only [sanasiaPriorY, dirEffect_sanasiaOut]; simp
  have τβ : ∀ k, dirEffect (sanasiaPriorY g (Sum.inr (Sum.inl k)))
      = 1 / (Fintype.card U : ℝ) := fun k => by
    simp only [sanasiaPriorY, dirEffect_sanasiaOut]; simp
  have τγ : dirEffect (sanasiaPriorY g (Sum.inr (Sum.inr ()))) = 0 := by
    simp only [sanasiaPriorY, dirEffect_sanasiaOut]; simp
  simp only [hα, hβ, hγ, τα, τβ, τγ, sub_zero]
  simp only [← FiniteDesign.E_const_mul, ← FiniteDesign.E_sum, ← FiniteDesign.E_add]
  exact D.E_congr fun ω => by rw [Finset.sum_add_distrib]; ring

/-- **Theorem C.1, corrected.** Under the paper's prior, [an LUE of `β̄` over SANASIA is the MIV
LUE](goal) whenever [its Lagrange condition holds on the support](hyp:hkkt):
`(σ_{α,i} + σ_{β,i} zᵢ) wᵢ + σ_γ dᵢᶻ ∑ⱼ dⱼᶻ wⱼ = λ_{α,i} + λ_{β,i} zᵢ + λ_{γ,i} dᵢᶻ` with `λ_γ`
constant along `h`-edges. -/
theorem sanasia_isMIV_of_kkt (σα σβ : U → ℝ) (σγ : ℝ) (hα : ∀ i, 0 ≤ σα i)
    (hβ : ∀ i, 0 ≤ σβ i) (hγ : 0 ≤ σγ) (D : FiniteDesign Ω) (a : Ω → U → Bool)
    {w : Ω → U → ℝ} (hw : IsLUE D a (SANASIA g) dirEffect w) (lamα lamβ lamγ : U → ℝ)
    (hlam : ∀ i i', g.ShareNbr i i' → lamγ i = lamγ i')
    (hkkt : ∀ ω, D.p ω ≠ 0 → ∀ i, (σα i + σβ i * treatInd i (a ω)) * w ω i
      + σγ * g.tdeg (a ω) i * ∑ j, g.tdeg (a ω) j * w ω j
        = lamα i + lamβ i * treatInd i (a ω) + lamγ i * g.tdeg (a ω) i)
    {w' : Ω → U → ℝ} (hw' : IsLUE D a (SANASIA g) dirEffect w') :
    ivar D a (sanasiaPriorQ σα σβ σγ) (sanasiaPriorY g) dirEffect w
      ≤ ivar D a (sanasiaPriorQ σα σβ σγ) (sanasiaPriorY g) dirEffect w' := by
  refine ivar_le_of_kkt D a _ (fun s => by rcases s with k | k | _ <;> simp [sanasiaPriorQ, *])
    _ (sanasiaPriorY_mem g) hw hw' ((sanasia_iff (sanasiaOut g lamα lamβ lamγ)).2
      ⟨lamα, lamβ, lamγ, hlam, rfl⟩) fun ω hω i => ?_
  rw [sanasiaPrior_crossMoment, hkkt ω hω i]
  rfl

end Prior

/-! ### The counterexample: triangle plus tail -/

section TriangleTail

/-- The [triangle-plus-tail network](goal) of §5.2 (0-indexed): `0, 1, 2` form a triangle and `3`
hangs off `2`. -/
def ttNbhd : InNbhd (Fin 4) where
  N := ![{1, 2}, {0, 2}, {0, 1, 3}, {2}]
  irrefl := by decide

/-- The [four support assignments](goal): `(0,1,0,0)`, `(0,1,0,1)`, `(1,0,1,0)`, `(1,1,0,0)`. -/
def ttAlloc : Fin 4 → Fin 4 → Bool :=
  ![![false, true, false, false], ![false, true, false, true], ![true, false, true, false],
    ![true, true, false, false]]

/-- The [uniform design on the four assignments](goal). -/
noncomputable def ttD : FiniteDesign (Fin 4) where
  p := fun _ => 1 / 4
  p_nonneg := fun _ => by norm_num
  p_sum := by simp

/-- The [treated degrees](goal) on the support. -/
def ttDeg : Fin 4 → Fin 4 → ℕ := ![![1, 0, 1, 0], ![1, 0, 2, 0], ![1, 2, 1, 1], ![1, 1, 2, 0]]

lemma tt_tdeg (ω i : Fin 4) : ttNbhd.tdeg (ttAlloc ω) i = ttDeg ω i := by
  revert ω i; decide

/-- On the triangle plus tail, [unit `2` (the paper's unit 3) has treated degree `1` when treated
and `2` when in control](goal) at every [assignment that treats exactly two units](hyp:hz). -/
lemma tt_tdeg_two (z : Fin 4 → Bool) (hz : (univ.filter fun j => z j = true).card = 2) :
    ttNbhd.tdeg z 2 = if z 2 then 1 else 2 := by
  revert z; decide

/-- **Example 5.7 (triangle plus tail).** For [any design supported on assignments that treat
exactly two units](hyp:hsupp) (for example the completely randomized design with two treated),
[no LUE of `β̄` exists under SANIA](goal): unit `2` (the paper's unit 3) neighbors every other
unit, so its treated degree is `1` when treated and `2` in control, violating Proposition 5.4. -/
theorem tt_no_lue_sania {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a : Ω → Fin 4 → Bool)
    (hsupp : ∀ ω, 0 < D.p ω → (univ.filter fun j => a ω j = true).card = 2) :
    ¬ ∃ w, IsLUE D a (SANIA ttNbhd) dirEffect w := by
  intro hex
  obtain ⟨d, ⟨ω, hω, h1, hd1⟩, ⟨ω', hω', h0, hd0⟩⟩ := (sania_exists_lue_iff ttNbhd D a).1 hex 2
  rw [tt_tdeg_two _ (hsupp ω hω), h1] at hd1
  rw [tt_tdeg_two _ (hsupp ω' hω'), h0] at hd0
  simp at hd1 hd0
  omega

/-- The [MIV LUE on this instance](goal), computed by solving the Lagrange system exactly. -/
noncomputable def wStar : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, -1, -1], ![-1, 0, 1 / 2, 1], ![1 / 2, -1, 1, 1], ![1 / 2, 1, -1 / 2, -1]]

lemma tt_share_all (γ : Fin 4 → ℝ) (hγ : ∀ i i', ttNbhd.ShareNbr i i' → γ i = γ i') (i : Fin 4) :
    γ i = γ 0 := by
  have h01 : γ 0 = γ 1 := hγ 0 1 ⟨2, by decide, by decide⟩
  have h02 : γ 0 = γ 2 := hγ 0 2 ⟨1, by decide, by decide⟩
  have h03 : γ 0 = γ 3 := hγ 0 3 ⟨2, by decide, by decide⟩
  fin_cases i <;> [rfl; exact h01.symm; exact h02.symm; exact h03.symm]

lemma tt_E (f : Fin 4 → ℝ) : ttD.E f = (f 0 + f 1 + f 2 + f 3) / 4 := by
  simp [FiniteDesign.E, ttD, Fin.sum_univ_four]; ring

/-- [`wStar` is an LUE of `β̄` over SANASIA](goal) on the triangle plus tail. -/
theorem tt_wStar_isLUE : IsLUE ttD ttAlloc (SANASIA ttNbhd) dirEffect wStar := by
  rw [sanasia_isLUE_iff]
  refine ⟨fun i => ?_, fun γ hγ => ?_⟩
  · simp only [tt_E]
    fin_cases i <;> simp [wStar, ttAlloc, treatInd] <;> norm_num
  · rw [Finset.sum_congr rfl fun i _ => by rw [tt_share_all γ hγ i], ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp only [tt_E, tt_tdeg, Fin.sum_univ_four]
    simp [wStar, ttDeg]; norm_num

/-- [`wStar` has the smallest integrated variance among all LUEs](goal) under the paper's prior
with every second moment equal to one (verified through the Lagrange condition with
`λ_α = (−7/2, −5, −9/2, −1)`, `λ_β = (5/2, 5, 9/2, 3)`, `λ_γ = 5/2`). -/
theorem tt_wStar_isMIV {w : Fin 4 → Fin 4 → ℝ}
    (hw : IsLUE ttD ttAlloc (SANASIA ttNbhd) dirEffect w) :
    ivar ttD ttAlloc (sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1) (sanasiaPriorY ttNbhd) dirEffect
        wStar
      ≤ ivar ttD ttAlloc (sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1) (sanasiaPriorY ttNbhd)
        dirEffect w := by
  refine sanasia_isMIV_of_kkt ttNbhd _ _ _ (fun _ => zero_le_one) (fun _ => zero_le_one)
    zero_le_one ttD ttAlloc tt_wStar_isLUE ![-7 / 2, -5, -9 / 2, -1] ![5 / 2, 5, 9 / 2, 3]
    (fun _ => 5 / 2) (fun _ _ _ => rfl) (fun ω _ i => ?_) hw
  simp only [tt_tdeg, Fin.sum_univ_four]
  fin_cases ω <;> fin_cases i <;> simp [wStar, ttAlloc, ttDeg, treatInd] <;> norm_num

/-- **`wStar` is the unique MIV LUE.** [Any LUE whose integrated variance is no larger than
`wStar`'s equals `wStar` at every assignment](goal) (the baseline draws make the objective
strictly convex). -/
theorem tt_wStar_unique {w : Fin 4 → Fin 4 → ℝ}
    (hw : IsLUE ttD ttAlloc (SANASIA ttNbhd) dirEffect w)
    (hle : ivar ttD ttAlloc (sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1) (sanasiaPriorY ttNbhd)
        dirEffect w
      ≤ ivar ttD ttAlloc (sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1) (sanasiaPriorY ttNbhd)
        dirEffect wStar) :
    w = wStar := by
  have hkkt : ∀ ω, ttD.p ω ≠ 0 → ∀ i,
      ∑ s, sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1 s * sanasiaPriorY ttNbhd s i (ttAlloc ω)
          * linEst ttAlloc wStar (sanasiaPriorY ttNbhd s) ω
        = sanasiaOut ttNbhd ![-7 / 2, -5, -9 / 2, -1] ![5 / 2, 5, 9 / 2, 3] (fun _ => 5 / 2) i
          (ttAlloc ω) := by
    intro ω _ i
    rw [sanasiaPrior_crossMoment]
    simp only [sanasiaOut, tt_tdeg, Fin.sum_univ_four]
    fin_cases ω <;> fin_cases i <;> simp [wStar, ttAlloc, ttDeg, treatInd] <;> norm_num
  have heq := ivar_eq_add ttD ttAlloc (sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1)
    (sanasiaPriorY ttNbhd) (sanasiaPriorY_mem ttNbhd) tt_wStar_isLUE hw
    ((sanasia_iff _).2 ⟨_, _, _, fun _ _ _ => rfl, rfl⟩) hkkt
  -- the extra term vanishes, and it dominates the baseline draws' `∑ᵢ E[(wᵢ − w*ᵢ)²]`
  set Δ : Fin 4 → Fin 4 → ℝ := fun ω i => w ω i - wStar ω i
  have hnn : ∀ s, 0 ≤ sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1 s
      * ttD.E (fun ω => (linEst ttAlloc Δ (sanasiaPriorY ttNbhd s) ω) ^ 2) := fun s => by
    refine mul_nonneg (by rcases s with k | k | _ <;> simp [sanasiaPriorQ]) ?_
    rw [tt_E]; positivity
  have hsum0 : ∑ s, sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1 s
      * ttD.E (fun ω => (linEst ttAlloc Δ (sanasiaPriorY ttNbhd s) ω) ^ 2) = 0 := by
    have := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => hnn s
    linarith
  funext ω i
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hnn s).1 hsum0 (Sum.inl i)
    (Finset.mem_univ _)
  have hlin : ∀ ω', linEst ttAlloc Δ (sanasiaPriorY ttNbhd (Sum.inl i)) ω' = Δ ω' i := by
    intro ω'
    simp only [linEst, sanasiaPriorY, sanasiaOut, zero_mul, add_zero]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  simp only [sanasiaPriorQ, one_mul, hlin, tt_E] at hk
  have h4 : Δ 0 i ^ 2 + Δ 1 i ^ 2 + Δ 2 i ^ 2 + Δ 3 i ^ 2 = 0 := by linarith
  have hΔ : Δ ω i = 0 := by
    have h4' : ∑ k, Δ k i ^ 2 = 0 := by rw [Fin.sum_univ_four]; exact h4
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (Δ k i)).1 h4' ω (Finset.mem_univ _))
  simpa [Δ, sub_eq_zero] using hΔ

/-- [The paper's second moment `σᵢ(z) = 1 + zᵢ + dᵢᶻ ∑ⱼ dⱼᶻ`](goal) on the instance. -/
noncomputable def ttSigmaSA (ω i : Fin 4) : ℝ :=
  1 + treatInd i (ttAlloc ω) + ttDeg ω i * ∑ j, (ttDeg ω j : ℝ)

/-- [`wStar` is not of the form of Theorem C.1](goal): no constants `Aᵢ`, `Bᵢ`, `R` give
`w*ᵢ(z) σᵢ(z) = Aᵢ + Bᵢ zᵢ + R dᵢᶻ` on the support. Unit 2 has the same own treatment and treated
degree under assignments 1 and 3 but different `∑ⱼ dⱼᶻ`. -/
theorem tt_wStar_not_paper_form :
    ¬ ∃ (A B : Fin 4 → ℝ) (R : ℝ), ∀ ω i,
      wStar ω i * ttSigmaSA ω i = A i + B i * treatInd i (ttAlloc ω) + R * ttDeg ω i := by
  rintro ⟨A, B, R, h⟩
  have h1 := h 1 2
  have h3 := h 3 2
  simp [wStar, ttSigmaSA, ttAlloc, ttDeg, treatInd, Fin.sum_univ_four] at h1 h3
  norm_num at h1 h3
  linarith

/-- **Theorem C.1 fails on the triangle plus tail.** For [any constants `A`, `B`, `R`](hyp:A,B,R),
if [the weights `(Aᵢ + Bᵢ zᵢ + R dᵢᶻ)/σᵢ(z)` of Theorem C.1's form are unbiased](hyp:hw), then
[their integrated variance is strictly larger than the MIV LUE's](goal). -/
theorem tt_paper_form_not_MIV (A B : Fin 4 → ℝ) (R : ℝ)
    (hw : IsLUE ttD ttAlloc (SANASIA ttNbhd) dirEffect
      (fun ω i => (A i + B i * treatInd i (ttAlloc ω) + R * ttDeg ω i) / ttSigmaSA ω i)) :
    ivar ttD ttAlloc (sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1) (sanasiaPriorY ttNbhd) dirEffect
        wStar
      < ivar ttD ttAlloc (sanasiaPriorQ (fun _ => 1) (fun _ => 1) 1) (sanasiaPriorY ttNbhd)
        dirEffect
        (fun ω i => (A i + B i * treatInd i (ttAlloc ω) + R * ttDeg ω i) / ttSigmaSA ω i) := by
  refine lt_of_le_of_ne (tt_wStar_isMIV hw) fun heq => tt_wStar_not_paper_form ⟨A, B, R, ?_⟩
  have hu := tt_wStar_unique hw heq.ge
  intro ω i
  have hσ : 0 < ttSigmaSA ω i := by
    have h0 : 0 ≤ treatInd i (ttAlloc ω) := by
      unfold treatInd; split_ifs <;> norm_num
    unfold ttSigmaSA
    have h1 : (0 : ℝ) ≤ ttDeg ω i * ∑ j, (ttDeg ω j : ℝ) := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => by positivity)
    linarith
  rw [← hu]
  field_simp

end TriangleTail

end ExperimentLib
