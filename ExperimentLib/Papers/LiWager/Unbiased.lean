/-
Li & Wager (arXiv:2007.13302v6), §4.1: the unbiased estimators of the total and indirect
effects (eqs. `Vhat`, `tau_tot_unbiased`, `tau_ind_unbiased_def`).

`vHatEst` has derivative `uTotEst` at `π' = π` (`lw_hasDerivAt_vHat`); `uTotEst = HT_DIR + uIndEst`
(`lw_uTot_eq_ht_add_uInd`); `uIndEst` is M22's `htAIE` on the graph (`lw_uInd_eq_htAIE`); so
`E[uTotEst] = d/dπ E_π[Ȳ]` (`lw_uTot_unbiased`) and `E[uIndEst] = τ̄_IND` (`lw_uInd_unbiased`)
whenever the outcomes respect the graph, in particular under Assumption 3 (`lw_unbiased_anon`).
-/
module

public import ExperimentLib.Papers.LiWager.Setting
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### §4.1: the unbiased estimators of the total and indirect effects -/


/-- The [unbiased estimator of the total effect](goal) (eq. `tau_tot_unbiased`)
`(1/n) ∑ᵢ Yᵢ((Mᵢ + Wᵢ)/π − (Nᵢ − Mᵢ + 1 − Wᵢ)/(1 − π))` on [a graph](hyp:G) at [the design
probability](hyp:π), for [potential outcomes](hyp:y) and [an assignment](hyp:z). -/
noncomputable def uTotEst (G : Graph U) (π : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, y i z *
    ((numTreatedNbrs G z i + treatInd i z) / π
      - (degR G i - numTreatedNbrs G z i + 1 - treatInd i z) / (1 - π))

/-- The [unbiased estimator of the indirect effect](goal) (eq. `tau_ind_unbiased_def`)
`(1/n) ∑ᵢ Yᵢ(Mᵢ/π − (Nᵢ − Mᵢ)/(1 − π))` on [a graph](hyp:G) at [the design probability](hyp:π),
for [potential outcomes](hyp:y) and [an assignment](hyp:z). -/
noncomputable def uIndEst (G : Graph U) (π : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, y i z *
    (numTreatedNbrs G z i / π - (degR G i - numTreatedNbrs G z i) / (1 - π))

/-- **Eq. `tau_ind_unbiased_def`.** `τ̂ᵁ_TOT = τ̂ᴴᵀ_DIR + τ̂ᵁ_IND`, for every assignment. -/
theorem lw_uTot_eq_ht_add_uInd (G : Graph U) (π : ℝ) (y : U → (U → Bool) → ℝ)
    (z : U → Bool) :
    uTotEst G π y z = htEst (fun _ : U => π) y z + uIndEst G π y z := by
  unfold uTotEst uIndEst
  rw [htEst_const_eq, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype U] in
lemma filter_nbrAdj [Fintype U] (G : Graph U) (i : U) :
    (univ.erase i).filter (nbrAdj G i) = G.N i := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, nbrAdj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    exact G.irrefl _ h

omit [Fintype U] [DecidableEq U] in
lemma htPair_const (π : ℝ) (y : U → (U → Bool) → ℝ) (i j : U) (z : U → Bool) :
    htPair (fun _ : U => π) y i j z =
      y j z * (treatInd i z / π - (1 - treatInd i z) / (1 - π)) := by
  unfold htPair treatInd
  by_cases h : z i <;> simp [h] <;> ring

/-- **`τ̂ᵁ_IND` is M22's HT estimator of the AIE** (eq. (A.3) of Hu, Li & Wager) on the graph:
relabeling the sum `∑ᵢ Yᵢ ∑_{j ∈ Nᵢ} (Wⱼ/π − (1 − Wⱼ)/(1 − π))` needs the graph undirected. -/
theorem lw_uInd_eq_htAIE (G : Graph U) (π : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) :
    uIndEst G π y z = htAIE (fun _ : U => π) (nbrAdj G) y z := by
  unfold uIndEst htAIE
  congr 1
  simp only [filter_nbrAdj, htPair_const]
  rw [sum_nbr_swap G (fun i j => y j z * (treatInd i z / π - (1 - treatInd i z) / (1 - π)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold numTreatedNbrs degR
  ring

/-- **§4.1: `τ̂ᵁ_IND` is unbiased for `τ̄_IND`** under Bernoulli(`π`), `0 < π < 1`, whenever the
outcomes respect the graph (M22's `E_htAIE_eq_aie_of_respectsGraph`). -/
theorem lw_uInd_unbiased (G : Graph U) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (y : U → (U → Bool) → ℝ) (hy : RespectsGraph (nbrAdj G) y) :
    (bernC π hπ0.le hπ1.le).E (uIndEst G π y) = aie (bernC π hπ0.le hπ1.le) y := by
  rw [FiniteDesign.E_congr _ (fun z => lw_uInd_eq_htAIE G π y z)]
  exact E_htAIE_eq_aie_of_respectsGraph y (fun _ => π) _ _ (fun _ => hπ0.ne')
    (fun _ => sub_ne_zero.mpr hπ1.ne')
    (nbrAdj G) hy

/-- **§4.1: `τ̂ᵁ_TOT` is unbiased for `τ̄_TOT(π) = d/dπ E_π[Ȳ]`** (eqs. `HH`, `Vbar`) under
Bernoulli(`π`), `0 < π < 1`, whenever the outcomes respect the graph; the target is also the
average overall effect. -/
theorem lw_uTot_unbiased (G : Graph U) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (y : U → (U → Bool) → ℝ) (hy : RespectsGraph (nbrAdj G) y) :
    (bernC π hπ0.le hπ1.le).E (uTotEst G π y)
        = deriv (fun s => bernPoly (fun _ : U => s) (meanOutcome y)) π
      ∧ (bernC π hπ0.le hπ1.le).E (uTotEst G π y) = aoe (bernC π hπ0.le hπ1.le) y := by
  have h : (bernC π hπ0.le hπ1.le).E (uTotEst G π y) = aoe (bernC π hπ0.le hπ1.le) y := by
    rw [FiniteDesign.E_congr _ (fun z => lw_uTot_eq_ht_add_uInd G π y z), FiniteDesign.E_add,
      hlw_ht_ade_unbiased y (fun _ => π) _ _ (fun _ => hπ0.ne')
        (fun _ => sub_ne_zero.mpr hπ1.ne'),
      lw_uInd_unbiased G π hπ0 hπ1 y hy, aoe_eq_ade_add_aie]
  exact ⟨h.trans (deriv_bernPoly_const_eq_aoe y π hπ0.le hπ1.le).symm, h⟩

/-- **§4.1 under Assumption 3.** With anonymous interference both unbiasedness claims hold with no
further condition: `E[τ̂ᵁ_TOT] = d/dπ E_π[Ȳ]` and `E[τ̂ᵁ_IND] = τ̄_IND`. -/
theorem lw_unbiased_anon (G : Graph U) (f : U → Bool → ℝ → ℝ) (π : ℝ) (hπ0 : 0 < π)
    (hπ1 : π < 1) :
    (bernC π hπ0.le hπ1.le).E (uTotEst G π (anonOutcome G f))
        = deriv (fun s => bernPoly (fun _ : U => s) (meanOutcome (anonOutcome G f))) π
      ∧ (bernC π hπ0.le hπ1.le).E (uIndEst G π (anonOutcome G f))
        = aie (bernC π hπ0.le hπ1.le) (anonOutcome G f) :=
  ⟨(lw_uTot_unbiased G π hπ0 hπ1 _ (lw_respectsGraph G f)).1,
    lw_uInd_unbiased G π hπ0 hπ1 _ (lw_respectsGraph G f)⟩

/-! ### Eq. `Vhat`: the derivative of the reweighted mean -/

/-- The [number of treated units in the closed neighborhood](goal) `Mᵢ + Wᵢ` of [unit
`i`](hyp:i) in [a graph](hyp:G) under [an assignment](hyp:z). -/
def closedTreated (G : Graph U) (z : U → Bool) (i : U) : ℕ :=
  ((insert i (G.N i)).filter (fun j => z j = true)).card

/-- The [number of control units in the closed neighborhood](goal) `(Nᵢ − Mᵢ) + (1 − Wᵢ)` of
[unit `i`](hyp:i) in [a graph](hyp:G) under [an assignment](hyp:z). -/
def closedCtrl (G : Graph U) (z : U → Bool) (i : U) : ℕ :=
  ((insert i (G.N i)).filter (fun j => z j = false)).card

/-- The [reweighted (HT) estimate of `V̄(π')`](goal) (eq. `Vhat`)
`(1/n) ∑ᵢ Yᵢ (π'/π)^{Mᵢ + Wᵢ} ((1 − π')/(1 − π))^{(Nᵢ − Mᵢ) + (1 − Wᵢ)}` on [a graph](hyp:G),
with [design probability](hyp:π), [outcomes](hyp:y), [an assignment](hyp:z), at [a target
probability](hyp:π'). -/
noncomputable def vHatEst (G : Graph U) (π : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool)
    (π' : ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, y i z *
    ((π' / π) ^ closedTreated G z i * ((1 - π') / (1 - π)) ^ closedCtrl G z i)

omit [Fintype U] in
lemma closedTreated_cast (G : Graph U) (z : U → Bool) (i : U) :
    (closedTreated G z i : ℝ) = numTreatedNbrs G z i + treatInd i z := by
  unfold closedTreated numTreatedNbrs
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_insert (G.irrefl i)]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, treatInd]
  ring

omit [Fintype U] in
lemma closedCtrl_cast (G : Graph U) (z : U → Bool) (i : U) :
    (closedCtrl G z i : ℝ) = degR G i - numTreatedNbrs G z i + 1 - treatInd i z := by
  have hc : ∀ j, (if z j = false then (1 : ℝ) else 0) = 1 - treatInd j z := fun j => by
    unfold treatInd; cases z j <;> simp
  unfold closedCtrl numTreatedNbrs degR
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_insert (G.irrefl i)]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hc, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **Eq. `tau_tot_unbiased`.** For every assignment, `π' ↦ V̂(π')` has derivative `τ̂ᵁ_TOT` at
`π' = π` (for `π ≠ 0, 1`). -/
theorem lw_hasDerivAt_vHat (G : Graph U) (π : ℝ) (hπ0 : π ≠ 0) (hπ1 : 1 - π ≠ 0)
    (y : U → (U → Bool) → ℝ) (z : U → Bool) :
    HasDerivAt (vHatEst G π y z) (uTotEst G π y z) π := by
  have key : ∀ i, HasDerivAt
      (fun t => y i z * ((t / π) ^ closedTreated G z i * ((1 - t) / (1 - π)) ^ closedCtrl G z i))
      (y i z * ((numTreatedNbrs G z i + treatInd i z) / π
        - (degR G i - numTreatedNbrs G z i + 1 - treatInd i z) / (1 - π))) π := by
    intro i
    have h1 := ((hasDerivAt_id' π).div_const π).fun_pow (closedTreated G z i)
    have h2 := (((hasDerivAt_id' π).const_sub (1 : ℝ)).div_const (1 - π)).fun_pow
      (closedCtrl G z i)
    refine ((h1.fun_mul h2).const_mul (y i z)).congr_deriv ?_
    rw [div_self hπ0, div_self hπ1, one_pow, one_pow, one_pow, one_pow, closedTreated_cast,
      closedCtrl_cast]
    ring
  have hsum := (HasDerivAt.fun_sum (u := univ) (fun i _ => key i)).const_mul
    (1 / (Fintype.card U : ℝ))
  exact hsum

end ExperimentLib
