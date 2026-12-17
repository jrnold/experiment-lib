module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.LinearStat
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Regularity
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Degrees
public import ExperimentLib.Statistics.DesignBased.FlipBounds
public import ExperimentLib.Core.GraphSum

/-!
# Linearization of the Horvitz–Thompson estimator under anonymous interference

On a fixed graph with Bernoulli(`π`) assignment, the Horvitz–Thompson estimator of the average
direct effect is a linear statistic of the centered assignment plus a remainder whose second
moment is bounded explicitly. This is Park and Wager's Lemma `move` (Lemma 7) for HT
([parkwager2026]), which cites Li and Wager's Lemma 2 ([liwager2022]); here it is proved directly.

## Main definitions

* `psi`: the coefficient `ψᵢ = fᵢ(1, π)/π + fᵢ(0, π)/(1 − π) + ∑_{j ∼ i} (fⱼ'(1, π) − fⱼ'(0, π))/dⱼ`
  (`rPart` plus `qPart`).
* `linHT`: the linear term `(1/n) ∑ᵢ ψᵢ (Wᵢ − π)`.
* `remHT`: the remainder `τ̂_HT − τ̄ − linHT`.
* `TaylorFlip`: the flip bound on second-order Taylor remainders that `ClassF` supplies.

## Main results

* `htPW_decomp`: the exact identity `τ̂_HT = c₀ + (1/n) ∑ᵢ ψᵢ (Wᵢ − π) + T₂ + T₃`, where
  `T₂ = (1/n) ∑ᵢ (Wᵢ − π) aᵢ (Rᵢ − π)` (`crossTerm`) and `T₃` collects the second-order Taylor
  remainders (`taylorTerm`). It needs every unit to have a neighbor.
* `taylorFlip_of_classF`: outcome functions in `ℱ` satisfy the flip bound.
* `E_remHT_sq_le`: with minimum degree at least `δ > 0`, coefficients `|aᵢ| ≤ A` and Taylor
  remainders obeying the flip bound with constant `K`,
  `E[remHT²] ≤ (4/n²) ∑ₖ ((A² + 4W²K²)/δ + A² degₖ/δ² + 10 W²K² degₖ²/δ³)` with
  `W = 1/π + 1/(1 − π)`. The proof is Efron–Stein: flipping `Wₖ` moves only unit `k`'s term and
  its neighbors' terms.

## Implementation notes

Moved from `Papers/ParkWager/Linearization.lean` (JRN-755).

## References

* [liwager2022]
* [parkwager2026]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased.AnonymousInterference

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The linear term and the remainders -/

section Defs

variable (G : Graph U) (f : U → Bool → ℝ → ℝ) (d : U → Bool → ℝ) (π : ℝ)

/-- [The unit part](goal) `fᵢ(1, π)/π + fᵢ(0, π)/(1 − π)` of `ψᵢ` for [outcome functions](hyp:f)
at [treatment probability](hyp:π), [unit](hyp:i). -/
noncomputable def rPart (i : U) : ℝ := f i true π / π + f i false π / (1 - π)

/-- [The graph part](goal) `∑_{j ∼ i} (dⱼ(1) − dⱼ(0))/dⱼ` of `ψᵢ` for [a graph](hyp:G) and
[derivatives at `π`](hyp:d), [unit](hyp:i); `dⱼ = max 1 degⱼ` is `G.degC j`. -/
noncomputable def qPart (i : U) : ℝ := ∑ j ∈ G.N i, (d j true - d j false) / G.degC j

/-- [The paper's `ψᵢ(Gₙ, vₙ)`](goal) (Lemma `move`) for [a graph](hyp:G), [outcome
functions](hyp:f), [their derivatives at `π`](hyp:d), [unit](hyp:i). -/
noncomputable def psi (i : U) : ℝ := rPart f π i + qPart G d i

/-- [The linear term](goal) `(1/n) ∑ᵢ ψᵢ (Wᵢ − π)` under [an assignment](hyp:z). -/
noncomputable def linHT (z : U → Bool) : ℝ := centeredLin π (psi G f d π) z

/-- [The derivative coefficient](goal) `aᵢ = dᵢ(1)/π + dᵢ(0)/(1 − π)` of [unit](hyp:i). -/
noncomputable def aCoef (i : U) : ℝ := d i true / π + d i false / (1 - π)

/-- [The second-order Taylor remainder at `π`](goal) `fᵢ(w, x) − fᵢ(w, π) − dᵢ(w)(x − π)` of
[unit](hyp:i) at [own treatment](hyp:w) and [exposure](hyp:x). -/
def taylorRem (i : U) (w : Bool) (x : ℝ) : ℝ := f i w x - f i w π - d i w * (x - π)

/-- [The cross term](goal) `T₂ = (1/n) ∑ᵢ (Wᵢ − π) aᵢ (Rᵢ − π)` under [an assignment](hyp:z). -/
noncomputable def crossTerm (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (treatInd i z - π) * aCoef d π i * (share G z i - π)

/-- [The Taylor term](goal) `T₃ = (1/n) ∑ᵢ ω(Wᵢ) gᵢ(Wᵢ, Rᵢ)` under [an assignment](hyp:z). -/
noncomputable def taylorTerm (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, pwWeight π (z i) * taylorRem f d π i (z i) (share G z i)

/-- [The Taylor-remainder flip bound with constant `K`](goal) for [outcome functions](hyp:f) and
[their derivatives at `π`](hyp:d): `|gᵢ(w, x) − gᵢ(w, y)| ≤ K (|x − π| + |y − π|) |x − y|` on
`[0, 1]`. -/
def TaylorFlip (K : ℝ) : Prop :=
  ∀ i w x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
    |taylorRem f d π i w x - taylorRem f d π i w y| ≤ K * (|x - π| + |y - π|) * |x - y|

end Defs

omit [Fintype U] [DecidableEq U] in
/-- The paper's class `ℱ` gives the flip bound with `K = C`, taking `dᵢ(w) = fᵢ'(w, π)`. -/
theorem taylorFlip_of_classF (f f' f'' : U → Bool → ℝ → ℝ) (C π : ℝ)
    (hπ : π ∈ Set.Icc (0 : ℝ) 1) (hF : ∀ i w, ClassF C (f i w) (f' i w) (f'' i w)) :
    TaylorFlip f (fun i w => f' i w π) π C := by
  intro i w x y hx hy
  exact (hF i w).taylor_flip hπ hx hy

omit [Fintype U] in
lemma share_mem_Icc (G : Graph U) (z : U → Bool) (i : U) : share G z i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold share
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ => by unfold treatInd; split_ifs <;> norm_num)
      (G.degC_pos i).le
  · rw [div_le_one (G.degC_pos i)]
    calc ∑ j ∈ G.N i, treatInd j z ≤ ∑ _j ∈ G.N i, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by unfold treatInd; split_ifs <;> norm_num
      _ = ((G.N i).card : ℝ) := by simp
      _ ≤ G.degC i := le_max_right _ _

omit [Fintype U] in
lemma degC_eq_card (G : Graph U) {i : U} (hN : (G.N i).Nonempty) :
    G.degC i = ((G.N i).card : ℝ) :=
  max_eq_right (by exact_mod_cast hN.card_pos)

omit [Fintype U] in
/-- With a neighbor, `Rᵢ − π = ∑_{j ∼ i} (Wⱼ − π)/dᵢ`. -/
lemma share_sub (G : Graph U) (z : U → Bool) (π : ℝ) {i : U} (hN : (G.N i).Nonempty) :
    share G z i - π = ∑ j ∈ G.N i, (treatInd j z - π) / G.degC i := by
  have hd := degC_eq_card G hN
  have hd0 : ((G.N i).card : ℝ) ≠ 0 := by exact_mod_cast hN.card_pos.ne'
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold share
  rw [hd]
  field_simp

/-- `ω(b) v(b) = (v(1) − v(0)) + (b − π)(v(1)/π + v(0)/(1 − π))`. -/
lemma pwWeight_mul (π : ℝ) (hπ0 : π ≠ 0) (hπ1 : 1 - π ≠ 0) (b : Bool) (v : Bool → ℝ) :
    pwWeight π b * v b
      = (v true - v false) + ((if b then 1 else 0) - π) * (v true / π + v false / (1 - π)) := by
  cases b <;> simp [pwWeight] <;> field_simp <;> ring

omit [DecidableEq U] in
/-- `τ̂_HT = (1/n) ∑ᵢ ω(Wᵢ) fᵢ(Wᵢ, Rᵢ)`. -/
lemma htPW_eq_pw (π : ℝ) (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) (z : U → Bool) :
    htPW π R f z = (1 / (Fintype.card U : ℝ)) * ∑ i, pwWeight π (z i) * f i (z i) (R z i) := by
  rw [htPW_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold treatInd
  cases z i <;> simp [pwWeight]

/-- **The exact decomposition behind Lemma `move`.** With [`π ∈ (0, 1)`](hyp:hπ0,hπ1) and [every
unit having a neighbor](hyp:hN),
[`τ̂_HT = (1/n) ∑ᵢ (fᵢ(1, π) − fᵢ(0, π)) + (1/n) ∑ᵢ ψᵢ (Wᵢ − π) + T₂ + T₃`](goal). -/
theorem htPW_decomp (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (hN : ∀ i, (G.N i).Nonempty) (f : U → Bool → ℝ → ℝ) (d : U → Bool → ℝ) (z : U → Bool) :
    htPW π (share G) f z
      = (1 / (Fintype.card U : ℝ)) * ∑ i, (f i true π - f i false π)
        + linHT G f d π z + crossTerm G d π z + taylorTerm G f d π z := by
  have hp0 : π ≠ 0 := hπ0.ne'
  have hp1 : 1 - π ≠ 0 := (sub_pos.mpr hπ1).ne'
  have h1 : ∀ i, pwWeight π (z i) * f i (z i) (share G z i)
      = (f i true π - f i false π) + (treatInd i z - π) * rPart f π i
        + (d i true - d i false) * (share G z i - π)
        + (treatInd i z - π) * aCoef d π i * (share G z i - π)
        + pwWeight π (z i) * taylorRem f d π i (z i) (share G z i) := by
    intro i
    have e1 := pwWeight_mul π hp0 hp1 (z i) (fun w => f i w π)
    have e2 := pwWeight_mul π hp0 hp1 (z i) (fun w => d i w)
    have e3 : f i (z i) (share G z i)
        = f i (z i) π + d i (z i) * (share G z i - π)
          + taylorRem f d π i (z i) (share G z i) := by unfold taylorRem; ring
    rw [e3, mul_add, mul_add, ← mul_assoc, e1, e2]
    unfold rPart aCoef treatInd
    ring
  have h2 : ∑ i, (d i true - d i false) * (share G z i - π)
      = ∑ i, psi G f d π i * (treatInd i z - π) - ∑ i, (treatInd i z - π) * rPart f π i := by
    rw [← Finset.sum_sub_distrib]
    have hs : ∀ i, (d i true - d i false) * (share G z i - π)
        = ∑ j ∈ G.N i, (d i true - d i false) * ((treatInd j z - π) / G.degC i) := by
      intro i
      rw [share_sub G z π (hN i), Finset.mul_sum]
    simp_rw [hs]
    rw [sum_nbr_swap G (fun i j => (d i true - d i false) * ((treatInd j z - π) / G.degC i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold psi qPart
    rw [add_mul, Finset.sum_mul]
    have : ∀ i ∈ G.N j, (d i true - d i false) * ((treatInd j z - π) / G.degC i)
        = (d i true - d i false) / G.degC i * (treatInd j z - π) := fun i _ => by ring
    rw [Finset.sum_congr rfl this]
    ring
  rw [htPW_eq_pw]
  simp_rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [h2]
  unfold linHT centeredLin crossTerm taylorTerm
  ring

/-! ### Flipping one coordinate -/

omit [Fintype U] in
lemma share_update_of_not_mem (G : Graph U) (z : U → Bool) {i k : U} (hk : k ∉ G.N i)
    (b : Bool) : share G (Function.update z k b) i = share G z i := by
  unfold share
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  simp [treatInd, Function.update_of_ne hjk]

omit [Fintype U] in
lemma share_sub_update (G : Graph U) (z : U → Bool) {i k : U} (hk : k ∈ G.N i) (b : Bool) :
    share G z i - share G (Function.update z k b) i
      = (treatInd k z - (if b then 1 else 0)) / G.degC i := by
  unfold share
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [treatInd]
  · intro j _ hj
    simp [treatInd, Function.update_of_ne hj]
  · intro h; exact absurd hk h

/-- **Flipping one coordinate of a local statistic.** For `F(W) = ∑ᵢ Ψᵢ(Wᵢ, Rᵢ)`, changing `Wₖ`
changes unit `k`'s own term and the terms of `k`'s neighbors only. -/
lemma share_local_flip (G : Graph U) (Ψ : U → Bool → ℝ → ℝ) (z : U → Bool) (k : U) (b : Bool) :
    (∑ i, Ψ i (z i) (share G z i))
        - ∑ i, Ψ i (Function.update z k b i) (share G (Function.update z k b) i)
      = (Ψ k (z k) (share G z k) - Ψ k b (share G z k))
        + ∑ i ∈ G.N k, (Ψ i (z i) (share G z i)
            - Ψ i (z i) (share G (Function.update z k b) i)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Function.update_self, share_update_of_not_mem G z (G.irrefl k)]
  · have h : ∀ i ∈ univ.erase k,
        (Ψ i (z i) (share G z i)
          - Ψ i (Function.update z k b i) (share G (Function.update z k b) i))
        = (Ψ i (z i) (share G z i)
          - Ψ i (z i) (share G (Function.update z k b) i)) := fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl h]
    refine (Finset.sum_subset (fun i hi => Finset.mem_erase.mpr
      ⟨by rintro rfl; exact G.irrefl _ hi, Finset.mem_univ i⟩) fun i _ hiN => ?_).symm
    have hki : k ∉ G.N i := fun h => hiN ((G.symm i k).mp h)
    rw [share_update_of_not_mem G z hki, sub_self]

/-- The coefficients `cᵏⱼ = 1{j ∼ k} aⱼ/dⱼ` of the neighbor part of the cross-term flip. -/
noncomputable def nbrCoef (G : Graph U) (d : U → Bool → ℝ) (π : ℝ) (k j : U) : ℝ :=
  if j ∈ G.N k then aCoef d π j / G.degC j else 0

/-- [The flip bound](goal) for `T₂ + T₃` at [coordinate](hyp:k) and [assignment](hyp:z), with
[`W = 1/π + 1/(1 − π)`](hyp:W) and [the Taylor constant](hyp:K). -/
noncomputable def flipBound (G : Graph U) (d : U → Bool → ℝ) (π W K : ℝ) (k : U) (z : U → Bool) :
    ℝ :=
  (1 / (Fintype.card U : ℝ)) *
    (|aCoef d π k| * |share G z k - π| + |∑ j, nbrCoef G d π k j * (treatInd j z - π)|
      + 2 * W * K * (share G z k - π) ^ 2
      + W * K * ∑ i ∈ G.N k, (2 * |share G z i - π| + 1 / G.degC i) / G.degC i)

omit [Fintype U] [DecidableEq U] in
lemma abs_ind_sub_ind_le (z : U → Bool) (k : U) (b : Bool) :
    |treatInd k z - (if b then 1 else 0)| ≤ 1 := by
  unfold treatInd
  cases z k <;> cases b <;> simp

lemma abs_pwWeight_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (b : Bool) :
    |pwWeight π b| ≤ 1 / π + 1 / (1 - π) := by
  have h1 : 0 < 1 / π := by positivity
  have h2 : 0 < 1 / (1 - π) := one_div_pos.mpr (sub_pos.mpr hπ1)
  cases b <;> simp only [pwWeight] <;>
    [rw [abs_neg, abs_of_pos h2]; rw [abs_of_pos h1]] <;> linarith

/-- **The flip bound for `T₂ + T₃`.** -/
theorem flip_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U) (f : U → Bool → ℝ → ℝ)
    (d : U → Bool → ℝ) (K : ℝ) (hK0 : 0 ≤ K) (hK : TaylorFlip f d π K) (z : U → Bool) (k : U)
    (b : Bool) :
    |(crossTerm G d π z + taylorTerm G f d π z)
        - (crossTerm G d π (Function.update z k b) + taylorTerm G f d π (Function.update z k b))|
      ≤ flipBound G d π (1 / π + 1 / (1 - π)) K k z := by
  set W := 1 / π + 1 / (1 - π) with hW
  have hW0 : 0 ≤ W := by
    have := abs_pwWeight_le π hπ0 hπ1 true
    exact (abs_nonneg _).trans this
  have hπI : π ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ0.le, hπ1.le⟩
  set z' := Function.update z k b with hz'
  -- The cross term.
  set Ψc : U → Bool → ℝ → ℝ := fun i w x => ((if w then 1 else 0) - π) * aCoef d π i * (x - π)
    with hΨc
  set Ψt : U → Bool → ℝ → ℝ := fun i w x => pwWeight π w * taylorRem f d π i w x with hΨt
  have hc : crossTerm G d π z - crossTerm G d π z'
      = (1 / (Fintype.card U : ℝ)) * ((Ψc k (z k) (share G z k) - Ψc k b (share G z k))
        + ∑ i ∈ G.N k, (Ψc i (z i) (share G z i) - Ψc i (z i) (share G z' i))) := by
    rw [← share_local_flip G Ψc z k b]
    unfold crossTerm
    rw [← mul_sub]
    rfl
  have ht : taylorTerm G f d π z - taylorTerm G f d π z'
      = (1 / (Fintype.card U : ℝ)) * ((Ψt k (z k) (share G z k) - Ψt k b (share G z k))
        + ∑ i ∈ G.N k, (Ψt i (z i) (share G z i) - Ψt i (z i) (share G z' i))) := by
    rw [← share_local_flip G Ψt z k b]
    unfold taylorTerm
    rw [← mul_sub]
  -- Bounds on the four pieces.
  have b1 : |Ψc k (z k) (share G z k) - Ψc k b (share G z k)|
      ≤ |aCoef d π k| * |share G z k - π| := by
    have : Ψc k (z k) (share G z k) - Ψc k b (share G z k)
        = (treatInd k z - (if b then 1 else 0)) * (aCoef d π k * (share G z k - π)) := by
      simp only [hΨc, treatInd]; ring
    rw [this, abs_mul, abs_mul]
    have := abs_ind_sub_ind_le z k b
    have h0 : 0 ≤ |aCoef d π k| * |share G z k - π| := by positivity
    nlinarith
  have b2 : |∑ i ∈ G.N k, (Ψc i (z i) (share G z i) - Ψc i (z i) (share G z' i))|
      ≤ |∑ j, nbrCoef G d π k j * (treatInd j z - π)| := by
    have e : ∑ i ∈ G.N k, (Ψc i (z i) (share G z i) - Ψc i (z i) (share G z' i))
        = (treatInd k z - (if b then 1 else 0)) * ∑ j, nbrCoef G d π k j * (treatInd j z - π) := by
      have e1 : ∀ i ∈ G.N k, Ψc i (z i) (share G z i) - Ψc i (z i) (share G z' i)
          = (treatInd k z - (if b then 1 else 0))
            * (aCoef d π i / G.degC i * (treatInd i z - π)) := by
        intro i hi
        have hs := share_sub_update G z ((G.symm k i).mp hi) b
        have hd := (G.degC_pos i).ne'
        simp only [hΨc]
        have : ((if z i then (1 : ℝ) else 0) - π) * aCoef d π i * (share G z i - π)
            - ((if z i then (1 : ℝ) else 0) - π) * aCoef d π i * (share G z' i - π)
            = ((if z i then (1 : ℝ) else 0) - π) * aCoef d π i
              * (share G z i - share G z' i) := by ring
        rw [this, hs]
        unfold treatInd
        field_simp
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
      congr 1
      unfold nbrCoef
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [e, abs_mul]
    have := abs_ind_sub_ind_le z k b
    have h0 := abs_nonneg (∑ j, nbrCoef G d π k j * (treatInd j z - π))
    nlinarith
  have hrem : ∀ i w x, x ∈ Set.Icc (0 : ℝ) 1 → |taylorRem f d π i w x| ≤ K * (x - π) ^ 2 := by
    intro i w x hx
    have h := hK i w x π hx hπI
    have h0 : taylorRem f d π i w π = 0 := by unfold taylorRem; ring
    rw [h0, sub_zero, sub_self, abs_zero, add_zero] at h
    calc |taylorRem f d π i w x| ≤ K * |x - π| * |x - π| := h
      _ = K * (x - π) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have b3 : |Ψt k (z k) (share G z k) - Ψt k b (share G z k)|
      ≤ 2 * W * K * (share G z k - π) ^ 2 := by
    have hI := share_mem_Icc G z k
    have r1 := hrem k (z k) _ hI
    have r2 := hrem k b _ hI
    have w1 := abs_pwWeight_le π hπ0 hπ1 (z k)
    have w2 := abs_pwWeight_le π hπ0 hπ1 b
    simp only [hΨt]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hq : 0 ≤ K * (share G z k - π) ^ 2 := by positivity
    calc |pwWeight π (z k)| * |taylorRem f d π k (z k) (share G z k)|
          + |pwWeight π b| * |taylorRem f d π k b (share G z k)|
        ≤ W * (K * (share G z k - π) ^ 2) + W * (K * (share G z k - π) ^ 2) := by
          gcongr
      _ = 2 * W * K * (share G z k - π) ^ 2 := by ring
  have b4 : |∑ i ∈ G.N k, (Ψt i (z i) (share G z i) - Ψt i (z i) (share G z' i))|
      ≤ W * K * ∑ i ∈ G.N k, (2 * |share G z i - π| + 1 / G.degC i) / G.degC i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hki : k ∈ G.N i := (G.symm k i).mp hi
    have hdpos := G.degC_pos i
    have hs := share_sub_update G z hki b
    have hdiff : |share G z i - share G z' i| ≤ 1 / G.degC i := by
      rw [hs, abs_div, abs_of_pos hdpos]
      exact div_le_div_of_nonneg_right (abs_ind_sub_ind_le z k b) hdpos.le
    have hI := share_mem_Icc G z i
    have hI' := share_mem_Icc G z' i
    have h' : |share G z' i - π| ≤ |share G z i - π| + 1 / G.degC i := by
      have := abs_sub_le (share G z' i) (share G z i) π
      rw [abs_sub_comm (share G z' i) (share G z i)] at this
      linarith
    have hf := hK i (z i) _ _ hI hI'
    have w1 := abs_pwWeight_le π hπ0 hπ1 (z i)
    simp only [hΨt]
    rw [← mul_sub, abs_mul]
    have hK1 : |taylorRem f d π i (z i) (share G z i) - taylorRem f d π i (z i) (share G z' i)|
        ≤ K * (2 * |share G z i - π| + 1 / G.degC i) * (1 / G.degC i) := by
      refine hf.trans ?_
      have hB : |share G z i - π| + |share G z' i - π| ≤ 2 * |share G z i - π| + 1 / G.degC i := by
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB hK0) hdiff (abs_nonneg _)
        (mul_nonneg hK0 (by positivity))
    have hfin := mul_le_mul w1 hK1 (abs_nonneg _) hW0
    rw [show W * K * ((2 * |share G z i - π| + 1 / G.degC i) / G.degC i)
        = W * (K * (2 * |share G z i - π| + 1 / G.degC i) * (1 / G.degC i)) by ring]
    exact hfin
  -- Assemble.
  have hsplit : (crossTerm G d π z + taylorTerm G f d π z)
      - (crossTerm G d π z' + taylorTerm G f d π z')
      = (crossTerm G d π z - crossTerm G d π z')
        + (taylorTerm G f d π z - taylorTerm G f d π z') := by
    ring
  rw [hsplit, hc, ht, ← mul_add, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / _)]
  unfold flipBound
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |(Ψc k (z k) (share G z k) - Ψc k b (share G z k)
          + ∑ i ∈ G.N k, (Ψc i (z i) (share G z i) - Ψc i (z i) (share G z' i)))
        + (Ψt k (z k) (share G z k) - Ψt k b (share G z k)
          + ∑ i ∈ G.N k, (Ψt i (z i) (share G z i) - Ψt i (z i) (share G z' i)))|
      ≤ |Ψc k (z k) (share G z k) - Ψc k b (share G z k)|
        + |∑ i ∈ G.N k, (Ψc i (z i) (share G z i) - Ψc i (z i) (share G z' i))|
        + |Ψt k (z k) (share G z k) - Ψt k b (share G z k)|
        + |∑ i ∈ G.N k, (Ψt i (z i) (share G z i) - Ψt i (z i) (share G z' i))| := by
        refine (abs_add_le _ _).trans ?_
        have := abs_add_le (Ψc k (z k) (share G z k) - Ψc k b (share G z k))
          (∑ i ∈ G.N k, (Ψc i (z i) (share G z i) - Ψc i (z i) (share G z' i)))
        have := abs_add_le (Ψt k (z k) (share G z k) - Ψt k b (share G z k))
          (∑ i ∈ G.N k, (Ψt i (z i) (share G z i) - Ψt i (z i) (share G z' i)))
        linarith
    _ ≤ _ := by linarith

/-! ### The second moment of the remainder -/

/-- [The remainder of Lemma `move`](goal) `τ̂_HT − τ̄ − (1/n) ∑ᵢ ψᵢ (Wᵢ − π)` under
[Bernoulli(`π`)](hyp:hπ0,hπ1), [a graph](hyp:G), [outcome functions](hyp:f), [derivatives at
`π`](hyp:d), at [an assignment](hyp:z). -/
noncomputable def remHT (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (G : Graph U) (f : U → Bool → ℝ → ℝ)
    (d : U → Bool → ℝ) (z : U → Bool) : ℝ :=
  htPW π (share G) f z - adePW (bern U π hπ0 hπ1) (share G) f - linHT G f d π z

lemma E_sq_le_of_abs_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {X Y : Ω → ℝ}
    (h : ∀ z, |X z| ≤ Y z) : D.E (fun z => X z ^ 2) ≤ D.E (fun z => Y z ^ 2) :=
  FiniteDesign.E_mono D fun z => by
    have := h z
    have h0 := abs_nonneg (X z)
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 this 2

/-- `E[(Rᵢ − π)²] ≤ 1/δ` when [`deg i ≥ δ > 0`](hyp:hδ,hdeg). -/
lemma E_share_sub_sq_le (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (G : Graph U) (i : U) {δ : ℝ}
    (hδ : 0 < δ) (hdeg : δ ≤ ((G.N i).card : ℝ)) :
    (bern U π hπ0 hπ1).E (fun z => (share G z i - π) ^ 2) ≤ 1 / δ := by
  have hpos : (0 : ℝ) < (G.N i).card := hδ.trans_le hdeg
  have hN : (G.N i).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  rw [E_share_sub_sq π hπ0 hπ1 G i hN]
  have hpq : π * (1 - π) ≤ 1 := by nlinarith
  calc π * (1 - π) / ((G.N i).card : ℝ) ≤ 1 / ((G.N i).card : ℝ) :=
        div_le_div_of_nonneg_right hpq hpos.le
    _ ≤ 1 / δ := one_div_le_one_div_of_le hδ hdeg

/-- **The second moment of one flip bound.** -/
theorem E_flipBound_sq_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (d : U → Bool → ℝ) (W K A δ : ℝ) (hδ : 0 < δ)
    (hdeg : ∀ i, δ ≤ ((G.N i).card : ℝ)) (hA : ∀ i, |aCoef d π i| ≤ A) (k : U) :
    (bern U π hπ0.le hπ1.le).E (fun z => flipBound G d π W K k z ^ 2)
      ≤ 4 / (Fintype.card U : ℝ) ^ 2 * (A ^ 2 / δ + A ^ 2 * ((G.N k).card : ℝ) / δ ^ 2
          + 4 * W ^ 2 * K ^ 2 / δ + 10 * W ^ 2 * K ^ 2 * ((G.N k).card : ℝ) ^ 2 / δ ^ 3) := by
  set D := bern U π hπ0.le hπ1.le with hD
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA k)
  have hdegC : ∀ i, G.degC i = ((G.N i).card : ℝ) := fun i =>
    degC_eq_card G (Finset.card_pos.mp (by exact_mod_cast hδ.trans_le (hdeg i)))
  have hdδ : ∀ i, δ ≤ G.degC i := fun i => (hdeg i).trans_eq (hdegC i).symm
  set x1 : (U → Bool) → ℝ := fun z => |aCoef d π k| * |share G z k - π| with hx1
  set x2 : (U → Bool) → ℝ := fun z => |∑ j, nbrCoef G d π k j * (treatInd j z - π)| with hx2
  set x3 : (U → Bool) → ℝ := fun z => 2 * W * K * (share G z k - π) ^ 2 with hx3
  set x4 : (U → Bool) → ℝ := fun z =>
    W * K * ∑ i ∈ G.N k, (2 * |share G z i - π| + 1 / G.degC i) / G.degC i with hx4
  have hpt : ∀ z, flipBound G d π W K k z ^ 2
      ≤ 4 / n ^ 2 * (x1 z ^ 2 + x2 z ^ 2 + x3 z ^ 2 + x4 z ^ 2) := by
    intro z
    have e : flipBound G d π W K k z = 1 / n * (x1 z + x2 z + x3 z + x4 z) := rfl
    rw [e, mul_pow, div_pow, one_pow]
    have h4 : (x1 z + x2 z + x3 z + x4 z) ^ 2
        ≤ 4 * (x1 z ^ 2 + x2 z ^ 2 + x3 z ^ 2 + x4 z ^ 2) := by
      nlinarith [sq_nonneg (x1 z - x2 z), sq_nonneg (x1 z - x3 z), sq_nonneg (x1 z - x4 z),
        sq_nonneg (x2 z - x3 z), sq_nonneg (x2 z - x4 z), sq_nonneg (x3 z - x4 z)]
    calc 1 / n ^ 2 * (x1 z + x2 z + x3 z + x4 z) ^ 2
        ≤ 1 / n ^ 2 * (4 * (x1 z ^ 2 + x2 z ^ 2 + x3 z ^ 2 + x4 z ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 / n ^ 2 * (x1 z ^ 2 + x2 z ^ 2 + x3 z ^ 2 + x4 z ^ 2) := by ring
  -- The four second moments.
  have e1 : D.E (fun z => x1 z ^ 2) ≤ A ^ 2 / δ := by
    have : ∀ z, x1 z ^ 2 = aCoef d π k ^ 2 * (share G z k - π) ^ 2 := fun z => by
      simp only [hx1]; rw [mul_pow, sq_abs, sq_abs]
    rw [D.E_congr this, D.E_const_mul]
    have hA2 : aCoef d π k ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA k) 2
    calc aCoef d π k ^ 2 * D.E (fun z => (share G z k - π) ^ 2) ≤ A ^ 2 * (1 / δ) :=
          mul_le_mul hA2 (E_share_sub_sq_le π hπ0.le hπ1.le G k hδ (hdeg k))
            (D.E_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      _ = A ^ 2 / δ := by ring
  have e2 : D.E (fun z => x2 z ^ 2) ≤ A ^ 2 * ((G.N k).card : ℝ) / δ ^ 2 := by
    have : ∀ z, x2 z ^ 2 = (∑ j, nbrCoef G d π k j * (treatInd j z - π)) ^ 2 := fun z => by
      simp only [hx2]; rw [sq_abs]
    rw [D.E_congr this, E_sq_lin π hπ0.le hπ1.le]
    have hc : ∀ j, nbrCoef G d π k j ^ 2 ≤ if j ∈ G.N k then A ^ 2 / δ ^ 2 else 0 := by
      intro j
      unfold nbrCoef
      split_ifs with hj
      · rw [div_pow]
        have hA2 : aCoef d π j ^ 2 ≤ A ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA j) 2
        have hd2 : δ ^ 2 ≤ G.degC j ^ 2 := pow_le_pow_left₀ hδ.le (hdδ j) 2
        exact div_le_div₀ (sq_nonneg _) hA2 (by positivity) hd2
      · simp
    have hsum : ∑ j, nbrCoef G d π k j ^ 2 ≤ A ^ 2 * ((G.N k).card : ℝ) / δ ^ 2 := by
      refine (Finset.sum_le_sum fun j _ => hc j).trans (le_of_eq ?_)
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    have hpq0 : 0 ≤ π * (1 - π) := mul_nonneg hπ0.le (sub_pos.mpr hπ1).le
    have hpq : π * (1 - π) ≤ 1 := by nlinarith
    have hs0 : 0 ≤ ∑ j, nbrCoef G d π k j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc π * (1 - π) * ∑ j, nbrCoef G d π k j ^ 2 ≤ 1 * ∑ j, nbrCoef G d π k j ^ 2 :=
          mul_le_mul_of_nonneg_right hpq hs0
      _ ≤ _ := by rw [one_mul]; exact hsum
  have e3 : D.E (fun z => x3 z ^ 2) ≤ 4 * W ^ 2 * K ^ 2 / δ := by
    have hpt3 : ∀ z, x3 z ^ 2 ≤ 4 * W ^ 2 * K ^ 2 * (share G z k - π) ^ 2 := by
      intro z
      have hI := share_mem_Icc G z k
      have hs : (share G z k - π) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_le]
        constructor <;> linarith [hI.1, hI.2]
      have h0 : 0 ≤ (share G z k - π) ^ 2 := sq_nonneg _
      simp only [hx3]
      have hWK : 0 ≤ 4 * W ^ 2 * K ^ 2 := by positivity
      calc (2 * W * K * (share G z k - π) ^ 2) ^ 2
          = 4 * W ^ 2 * K ^ 2 * ((share G z k - π) ^ 2 * (share G z k - π) ^ 2) := by ring
        _ ≤ 4 * W ^ 2 * K ^ 2 * (1 * (share G z k - π) ^ 2) := by
          gcongr
        _ = _ := by ring
    calc D.E (fun z => x3 z ^ 2) ≤ D.E (fun z => 4 * W ^ 2 * K ^ 2 * (share G z k - π) ^ 2) :=
          FiniteDesign.E_mono D hpt3
      _ ≤ 4 * W ^ 2 * K ^ 2 * (1 / δ) := by
          rw [D.E_const_mul]
          exact mul_le_mul_of_nonneg_left (E_share_sub_sq_le π hπ0.le hπ1.le G k hδ (hdeg k))
            (by positivity)
      _ = _ := by ring
  have e4 : D.E (fun z => x4 z ^ 2)
      ≤ 10 * W ^ 2 * K ^ 2 * ((G.N k).card : ℝ) ^ 2 / δ ^ 3 := by
    set b : U → (U → Bool) → ℝ := fun i z => (2 * |share G z i - π| + 1 / G.degC i) / G.degC i
      with hb
    have hpt4 : ∀ z, x4 z ^ 2 ≤ W ^ 2 * K ^ 2 * (((G.N k).card : ℝ) * ∑ i ∈ G.N k, b i z ^ 2) := by
      intro z
      have hcs := sq_sum_le_card_mul_sum_sq (s := G.N k) (f := fun i => b i z)
      simp only [hx4]
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hEb : ∀ i, D.E (fun z => b i z ^ 2) ≤ 10 / δ ^ 3 := by
      intro i
      have hdp := G.degC_pos i
      have hd1 : 1 ≤ G.degC i := le_max_left _ _
      have hpt : ∀ z, b i z ^ 2 ≤ (8 * (share G z i - π) ^ 2 + 2 / G.degC i) / G.degC i ^ 2 := by
        intro z
        simp only [hb]
        rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : (1 / G.degC i) ^ 2 ≤ 1 / G.degC i := by
          rw [one_div, inv_pow]
          exact inv_anti₀ hdp (by nlinarith)
        have h2 := sq_abs (share G z i - π)
        have h3 : (2 * |share G z i - π| + 1 / G.degC i) ^ 2
            ≤ 8 * |share G z i - π| ^ 2 + 2 * (1 / G.degC i) ^ 2 := by
          nlinarith [sq_nonneg (2 * |share G z i - π| - 1 / G.degC i)]
        have h4 : 2 / G.degC i = 2 * (1 / G.degC i) := by ring
        rw [h4]
        linarith
      calc D.E (fun z => b i z ^ 2)
          ≤ D.E (fun z => (8 * (share G z i - π) ^ 2 + 2 / G.degC i) / G.degC i ^ 2) :=
            FiniteDesign.E_mono D hpt
        _ = (8 * D.E (fun z => (share G z i - π) ^ 2) + 2 / G.degC i) / G.degC i ^ 2 := by
            rw [show (fun z => (8 * (share G z i - π) ^ 2 + 2 / G.degC i) / G.degC i ^ 2)
                = fun z => (1 / G.degC i ^ 2) * (8 * (share G z i - π) ^ 2) +
                    (2 / G.degC i) / G.degC i ^ 2 by funext z; ring]
            rw [D.E_add, D.E_const_mul, D.E_const_mul, D.E_const]
            ring
        _ ≤ (8 * (1 / δ) + 2 / δ) / δ ^ 2 := by
            have hE := E_share_sub_sq_le π hπ0.le hπ1.le G i hδ (hdeg i)
            have hdi := hdδ i
            have hnum : 8 * D.E (fun z => (share G z i - π) ^ 2) + 2 / G.degC i
                ≤ 8 * (1 / δ) + 2 / δ := by
              have : 2 / G.degC i ≤ 2 / δ := div_le_div_of_nonneg_left (by norm_num) hδ hdi
              linarith
            have hnum0 : 0 ≤ 8 * D.E (fun z => (share G z i - π) ^ 2) + 2 / G.degC i := by
              have := D.E_nonneg (X := fun z => (share G z i - π) ^ 2) fun _ => sq_nonneg _
              positivity
            exact div_le_div₀ (by positivity) hnum (by positivity)
              (pow_le_pow_left₀ hδ.le hdi 2)
        _ = 10 / δ ^ 3 := by field_simp; ring
    calc D.E (fun z => x4 z ^ 2)
        ≤ D.E (fun z => W ^ 2 * K ^ 2 * (((G.N k).card : ℝ) * ∑ i ∈ G.N k, b i z ^ 2)) :=
          FiniteDesign.E_mono D hpt4
      _ = W ^ 2 * K ^ 2 * (((G.N k).card : ℝ) * ∑ i ∈ G.N k, D.E (fun z => b i z ^ 2)) := by
          rw [D.E_const_mul, D.E_const_mul, D.E_sum]
      _ ≤ W ^ 2 * K ^ 2 * (((G.N k).card : ℝ) * ∑ _i ∈ G.N k, 10 / δ ^ 3) := by
          gcongr with i hi
          exact hEb i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc D.E (fun z => flipBound G d π W K k z ^ 2)
      ≤ D.E (fun z => 4 / n ^ 2 * (x1 z ^ 2 + x2 z ^ 2 + x3 z ^ 2 + x4 z ^ 2)) :=
        FiniteDesign.E_mono D hpt
    _ = 4 / n ^ 2 * (D.E (fun z => x1 z ^ 2) + D.E (fun z => x2 z ^ 2) + D.E (fun z => x3 z ^ 2)
          + D.E (fun z => x4 z ^ 2)) := by
        rw [D.E_const_mul, D.E_add, D.E_add, D.E_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [e1, e2, e3, e4]) (by positivity)

/-- **Lemma `move` for HT with an explicit bound.** Under [Bernoulli(`π`),
`π ∈ (0, 1)`](hyp:hπ0,hπ1), on [a graph](hyp:G) with [minimum degree at least `δ > 0`](hyp:hδ,hdeg),
[derivative coefficients `|aᵢ| ≤ A`](hyp:hA) and [Taylor remainders with flip constant
`K ≥ 0`](hyp:hK0,hK), [`E[(τ̂_HT − τ̄ − (1/n) ∑ ψᵢ (Wᵢ − π))²]
  ≤ (4/n²) ∑ₖ ((A² + 4W²K²)/δ + A² degₖ/δ² + 10 W²K² degₖ²/δ³)`](goal),
`W = 1/π + 1/(1 − π)`. -/
theorem E_remHT_sq_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U) (f : U → Bool → ℝ → ℝ)
    (d : U → Bool → ℝ) (K A δ : ℝ) (hK0 : 0 ≤ K) (hK : TaylorFlip f d π K) (hδ : 0 < δ)
    (hdeg : ∀ i, δ ≤ ((G.N i).card : ℝ)) (hA : ∀ i, |aCoef d π i| ≤ A) :
    (bern U π hπ0.le hπ1.le).E (fun z => remHT π hπ0.le hπ1.le G f d z ^ 2)
      ≤ 4 / (Fintype.card U : ℝ) ^ 2 * ∑ k, ((A ^ 2 + 4 * (1 / π + 1 / (1 - π)) ^ 2 * K ^ 2) / δ
          + A ^ 2 * ((G.N k).card : ℝ) / δ ^ 2
          + 10 * (1 / π + 1 / (1 - π)) ^ 2 * K ^ 2 * ((G.N k).card : ℝ) ^ 2 / δ ^ 3) := by
  set W := 1 / π + 1 / (1 - π) with hW
  set D := bern U π hπ0.le hπ1.le with hD
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (abs_pwWeight_le π hπ0 hπ1 true)
  have hN : ∀ i, (G.N i).Nonempty := fun i =>
    Finset.card_pos.mp (by exact_mod_cast hδ.trans_le (hdeg i))
  set c0 : ℝ := (1 / (Fintype.card U : ℝ)) * ∑ i, (f i true π - f i false π)
  have hrem : ∀ z, remHT π hπ0.le hπ1.le G f d z
      = c0 - adePW D (share G) f + (crossTerm G d π z + taylorTerm G f d π z) := by
    intro z
    unfold remHT
    rw [htPW_decomp π hπ0 hπ1 G hN f d z]
    ring
  have hmean : D.E (remHT π hπ0.le hπ1.le G f d) = 0 := by
    unfold remHT
    rw [D.E_sub, D.E_sub, D.E_const, htPW_unbiased π hπ0 hπ1 G f]
    unfold linHT
    rw [E_centeredLin]
    ring
  have hvar : D.Var (remHT π hπ0.le hπ1.le G f d)
      ≤ ∑ k, D.E (fun z => flipBound G d π W K k z ^ 2) := by
    change (prodDesign (fun _ : U => coinDesign π hπ0.le hπ1.le)).Var _ ≤ _
    refine lw_var_le_sum_flip (fun _ : U => coinDesign π hπ0.le hπ1.le) _ _ fun k z b => ?_
    rw [hrem z, hrem (Function.update z k b)]
    have := flip_le π hπ0 hπ1 G f d K hK0 hK z k b
    rw [← hW] at this
    convert this using 2
    ring
  have hE2 : D.E (fun z => remHT π hπ0.le hπ1.le G f d z ^ 2)
      = D.Var (remHT π hπ0.le hπ1.le G f d) := by
    rw [D.Var_eq, hmean]
    ring
  rw [hE2]
  refine hvar.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (E_flipBound_sq_le π hπ0 hπ1 G d W K A δ hδ hdeg hA k).trans (le_of_eq ?_)
  ring

end ExperimentLib.Statistics.DesignBased.AnonymousInterference
