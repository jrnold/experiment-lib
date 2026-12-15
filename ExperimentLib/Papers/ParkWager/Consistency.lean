/-
Park & Wager (arXiv:2603.25032v2): second-moment tools and consistency of HT.

Bernoulli(`π`) assignment, `0 < π < 1`, anonymous interference `Yᵢ = fᵢ(Wᵢ, Rᵢ)` on a simple graph.
`E_share_sub_sq` (`E[(Rᵢ − π)²] = π(1 − π)/degᵢ`), the variance bound
`Var τ̂_HT ≤ 2C²/(nπ(1 − π)) + 2L² (1/n) ∑ᵢ 1/degᵢ` (`var_htPW_le`, `var_htPW_le_minDeg`) and
consistency when the minimum degree diverges (`ht_consistent`). The paper does not state
consistency separately; it is the first-moment shadow of Theorem 1 and needs no cut-norm
convergence.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import Causalean.Experimentation.DesignBased.IndepSummandsCLT
public import Causalean.Experimentation.DesignBased.Slutsky
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import ExperimentLib.Papers.ParkWager.Degrees
@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace ParkWager

/-! ### Second-moment tools -/

section Tools

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

lemma var_eq_E_sq_dev (X : Ω → ℝ) : D.Var X = D.E (fun z => (X z - D.E X) ^ 2) := rfl

/-- **Markov's inequality on the second moment:** `P(|X| ≥ ε) ≤ E[X²]/ε²`. -/
theorem Pr_le_E_sq (X : Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    D.Pr (fun z => ε ≤ |X z|) ≤ D.E (fun z => X z ^ 2) / ε ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  unfold FiniteDesign.Pr
  rw [← D.E_mul_const]
  refine FiniteDesign.E_mono D fun z => ?_
  unfold FiniteDesign.ind
  split_ifs with h
  · have : ε ^ 2 ≤ X z ^ 2 := by
      rw [← sq_abs (X z)]
      exact pow_le_pow_left₀ hε.le h 2
    linarith
  · simp only [zero_mul]
    positivity

lemma E_sq_add_le (X Y : Ω → ℝ) :
    D.E (fun z => (X z + Y z) ^ 2) ≤ 2 * D.E (fun z => X z ^ 2) + 2 * D.E (fun z => Y z ^ 2) := by
  rw [← D.E_const_mul, ← D.E_const_mul, ← D.E_add]
  exact FiniteDesign.E_mono D fun z => by nlinarith [sq_nonneg (X z - Y z)]

/-- `E[((1/m) ∑ᵢ Yᵢ)²] ≤ (1/m) ∑ᵢ E[Yᵢ²]`. -/
lemma E_sq_avg_le {ι : Type*} [Fintype ι] (Y : ι → Ω → ℝ) :
    D.E (fun z => ((1 / (Fintype.card ι : ℝ)) * ∑ i, Y i z) ^ 2)
      ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i, D.E (fun z => Y i z ^ 2) := by
  rw [← D.E_sum, ← D.E_const_mul]
  refine FiniteDesign.E_mono D fun z => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => Y i z)
    rw [Finset.card_univ] at hcs
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
    rw [mul_pow, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc (∑ i, Y i z) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, Y i z ^ 2 := hcs
      _ = (1 / (Fintype.card ι : ℝ) * ∑ i, Y i z ^ 2) * (Fintype.card ι : ℝ) ^ 2 := by
          field_simp

end Tools

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Linear forms in the centered assignment -/

/-- `E[(∑ⱼ cⱼ (Wⱼ − π))²] = π(1 − π) ∑ⱼ cⱼ²` under Bernoulli(`π`). -/
theorem E_sq_lin (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (c : U → ℝ) :
    (bern U π hπ0 hπ1).E (fun z => (∑ j, c j * (treatInd j z - π)) ^ 2)
      = π * (1 - π) * ∑ j, c j ^ 2 := by
  set D := bern U π hπ0 hπ1 with hD
  have hE : D.E (fun z => ∑ j, c j * (treatInd j z - π)) = 0 := by
    rw [D.E_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [D.E_const_mul, D.E_sub, D.E_const]
    have h : D.E (fun z => treatInd j z) = π :=
      bernoulliDesign_E_treat (fun _ : U => π) (fun _ => hπ0) (fun _ => hπ1) j
    rw [h]
    ring
  have hV := FiniteDesign.Var_prod_linear_comb (fun _ : U => coinDesign π hπ0 hπ1) c
    (fun _ b => (if b then (1 : ℝ) else 0) - π)
  have hv : (coinDesign π hπ0 hπ1).Var (fun b => (if b then (1 : ℝ) else 0) - π)
      = π * (1 - π) := by
    rw [FiniteDesign.Var_eq, coinDesign_E, coinDesign_E]
    simp
    ring
  have hVar : D.Var (fun z => ∑ j, c j * (treatInd j z - π)) = π * (1 - π) * ∑ j, c j ^ 2 := by
    change (prodDesign (fun _ : U => coinDesign π hπ0 hπ1)).Var
      (fun w => ∑ i, c i * (fun (_ : U) (b : Bool) => (if b then (1 : ℝ) else 0) - π) i (w i))
      = _
    rw [hV]
    simp only [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := D.Var_eq (fun z => ∑ j, c j * (treatInd j z - π))
  rw [hE, hVar] at h2
  linarith

/-- **`E[(Rᵢ − π)²] = π(1 − π)/degᵢ`** for a unit with [at least one neighbor](hyp:hN). -/
theorem E_share_sub_sq (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (G : Graph U) (i : U)
    (hN : (G.N i).Nonempty) :
    (bern U π hπ0 hπ1).E (fun z => (share G z i - π) ^ 2) = π * (1 - π) / (G.N i).card := by
  have hcard : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast hN.card_pos
  have hd : G.degC i = ((G.N i).card : ℝ) := max_eq_right hcard
  have hd0 : ((G.N i).card : ℝ) ≠ 0 := by linarith
  set c : U → ℝ := fun j => (if j ∈ G.N i then 1 else 0) / ((G.N i).card : ℝ) with hc
  have hlin : ∀ z, share G z i - π = ∑ j, c j * (treatInd j z - π) := by
    intro z
    have e1 : ∑ j, c j * (treatInd j z - π) = ∑ j ∈ G.N i, c j * (treatInd j z - π) :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [c, hj]).symm
    have e2 : ∑ j ∈ G.N i, c j * (treatInd j z - π)
        = ∑ j ∈ G.N i, (treatInd j z - π) / ((G.N i).card : ℝ) :=
      Finset.sum_congr rfl fun j hj => by simp only [c, hj, ite_true]; ring
    rw [e1, e2, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold share
    rw [hd]
    field_simp
  rw [(bern U π hπ0 hπ1).E_congr (fun z => by rw [hlin z]), E_sq_lin]
  have hs : ∑ j, c j ^ 2 = 1 / ((G.N i).card : ℝ) := by
    have : ∀ j, c j ^ 2 = (if j ∈ G.N i then 1 else 0) / ((G.N i).card : ℝ) ^ 2 := by
      intro j
      by_cases hj : j ∈ G.N i <;> simp [c, hj]
    simp only [this]
    rw [← Finset.sum_div, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    field_simp
  rw [hs]
  ring

/-! ### Consistency -/

/-- The [Horvitz–Thompson weight](goal) `ω(b) = b/π − (1 − b)/(1 − π)` of [a unit's
treatment](hyp:b) under [treatment probability](hyp:π) `π`. -/
noncomputable def pwWeight (π : ℝ) : Bool → ℝ
  | true => 1 / π
  | false => -(1 / (1 - π))

lemma E_pwWeight_sq (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (i : U) :
    (bern U π hπ0.le hπ1.le).E (fun z => pwWeight π (z i) ^ 2) = 1 / (π * (1 - π)) := by
  have h := bernoulliDesign_E_treatInd (fun _ : U => π) (fun _ => hπ0.le) (fun _ => hπ1.le) i
    (fun b => pwWeight π b ^ 2)
  rw [h]
  have h1 : (1 - π) ≠ 0 := by linarith
  simp only [pwWeight]
  field_simp
  ring

omit [DecidableEq U] in
/-- `τ̂_HT = A + B` with `A = (1/n) ∑ᵢ ω(Wᵢ) fᵢ(Wᵢ, π)` (independent summands) and
`B = (1/n) ∑ᵢ ω(Wᵢ) (fᵢ(Wᵢ, Rᵢ) − fᵢ(Wᵢ, π))`. -/
theorem htPW_split (π : ℝ) (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) (z : U → Bool) :
    htPW π R f z = (1 / (Fintype.card U : ℝ)) * ∑ i, pwWeight π (z i) * f i (z i) π
      + (1 / (Fintype.card U : ℝ)) *
          ∑ i, pwWeight π (z i) * (f i (z i) (R z i) - f i (z i) π) := by
  rw [htPW_eq, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold treatInd
  cases z i <;> simp [pwWeight] <;> ring

/-- `Var(A) ≤ C²/(n π (1 − π))` when [`|fᵢ(w, π)| ≤ C`](hyp:hC). -/
theorem var_htMain_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (f : U → Bool → ℝ → ℝ) (C : ℝ)
    (hC : ∀ i w, |f i w π| ≤ C) :
    (bern U π hπ0.le hπ1.le).Var
        (fun z => (1 / (Fintype.card U : ℝ)) * ∑ i, pwWeight π (z i) * f i (z i) π)
      ≤ C ^ 2 / ((Fintype.card U : ℝ) * (π * (1 - π))) := by
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have h1 : (1 - π) ≠ 0 := by linarith
  have hq : 0 < 1 - π := by linarith
  have key := FiniteDesign.Var_prod_linear_comb (fun _ : U => coinDesign π hπ0.le hπ1.le)
    (fun _ => 1 / n) (fun i b => pwWeight π b * f i b π)
  have hv : ∀ i, (coinDesign π hπ0.le hπ1.le).Var (fun b => pwWeight π b * f i b π)
      ≤ C ^ 2 / (π * (1 - π)) := by
    intro i
    refine (Statistics.DesignBased.Var_le_E_sq _ _).trans ?_
    rw [coinDesign_E]
    have ht : f i true π ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC i true) 2
    have hf : f i false π ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC i false) 2
    have e : π * (pwWeight π true * f i true π) ^ 2 + (1 - π) * (pwWeight π false * f i false π) ^ 2
        = f i true π ^ 2 / π + f i false π ^ 2 / (1 - π) := by
      simp only [pwWeight]
      field_simp
    rw [e]
    calc f i true π ^ 2 / π + f i false π ^ 2 / (1 - π) ≤ C ^ 2 / π + C ^ 2 / (1 - π) :=
          add_le_add (div_le_div_of_nonneg_right ht hπ0.le) (div_le_div_of_nonneg_right hf hq.le)
      _ = C ^ 2 / (π * (1 - π)) := by field_simp; ring
  change (prodDesign (fun _ : U => coinDesign π hπ0.le hπ1.le)).Var
      (fun z => 1 / n * ∑ i, pwWeight π (z i) * f i (z i) π) ≤ _
  have hfun : (fun z : U → Bool => 1 / n * ∑ i, pwWeight π (z i) * f i (z i) π)
      = fun w => ∑ i, (fun _ : U => 1 / n) i * (fun i b => pwWeight π b * f i b π) i (w i) := by
    funext w
    rw [Finset.mul_sum]
  rw [hfun, key]
  calc ∑ i, (1 / n) ^ 2 * (coinDesign π hπ0.le hπ1.le).Var (fun b => pwWeight π b * f i b π)
      ≤ ∑ _i : U, (1 / n) ^ 2 * (C ^ 2 / (π * (1 - π))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (by positivity)
    _ = C ^ 2 / (n * (π * (1 - π))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
        rcases eq_or_ne n 0 with h0 | h0
        · simp [h0]
        · field_simp

/-- `E[B²] ≤ L² (1/n) ∑ᵢ 1/degᵢ` when [each `fᵢ(w, ·)` is `L`-Lipschitz at `π` on
`[0, 1]`](hyp:hL) and [no unit is isolated](hyp:hN). The proof uses that `Rᵢ` ignores `Wᵢ`, so
`E[ω(Wᵢ)² (Rᵢ − π)²] = E[ω(Wᵢ)²] E[(Rᵢ − π)²] = 1/degᵢ`. -/
theorem E_htRem_sq_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (f : U → Bool → ℝ → ℝ) (L : ℝ)
    (hL : ∀ i w x, 0 ≤ x → x ≤ 1 → |f i w x - f i w π| ≤ L * |x - π|)
    (hN : ∀ i, (G.N i).Nonempty) :
    (bern U π hπ0.le hπ1.le).E (fun z => ((1 / (Fintype.card U : ℝ)) *
        ∑ i, pwWeight π (z i) * (f i (z i) (share G z i) - f i (z i) π)) ^ 2)
      ≤ L ^ 2 * ((1 / (Fintype.card U : ℝ)) * ∑ i, 1 / ((G.N i).card : ℝ)) := by
  set D := bern U π hπ0.le hπ1.le with hD
  refine (E_sq_avg_le D _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfac : D.E (fun z => pwWeight π (z i) ^ 2 * (share G z i - π) ^ 2)
      = D.E (fun z => pwWeight π (z i) ^ 2) * D.E (fun z => (share G z i - π) ^ 2) := by
    refine FiniteDesign.E_prod_block_mul (fun _ : U => coinDesign π hπ0.le hπ1.le) {i}
      (fun z => pwWeight π (z i) ^ 2) (fun z => (share G z i - π) ^ 2) ?_ ?_
    · intro w w' h
      rw [h i (Finset.mem_singleton_self i)]
    · intro w w' h
      have : share G w i = share G w' i := by
        unfold share
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ∉ ({i} : Finset U) := by
          rw [Finset.mem_singleton]; exact ne_of_mem_N G hj
        simp [treatInd, h j hji]
      rw [this]
  have hpt : ∀ z, (pwWeight π (z i) * (f i (z i) (share G z i) - f i (z i) π)) ^ 2
      ≤ L ^ 2 * (pwWeight π (z i) ^ 2 * (share G z i - π) ^ 2) := by
    intro z
    have hs0 : 0 ≤ share G z i := by
      unfold share
      exact div_nonneg (Finset.sum_nonneg fun j _ => by unfold treatInd; split_ifs <;> norm_num)
        (G.degC_pos i).le
    have hs1 : share G z i ≤ 1 := by
      unfold share
      rw [div_le_one (G.degC_pos i)]
      calc ∑ j ∈ G.N i, treatInd j z ≤ ∑ _j ∈ G.N i, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by unfold treatInd; split_ifs <;> norm_num
        _ = ((G.N i).card : ℝ) := by simp
        _ ≤ G.degC i := le_max_right _ _
    have he := hL i (z i) (share G z i) hs0 hs1
    have he2 : (f i (z i) (share G z i) - f i (z i) π) ^ 2 ≤ L ^ 2 * (share G z i - π) ^ 2 := by
      rw [← sq_abs, ← sq_abs (share G z i - π), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [mul_pow]
    nlinarith [sq_nonneg (pwWeight π (z i))]
  calc D.E (fun z => (pwWeight π (z i) * (f i (z i) (share G z i) - f i (z i) π)) ^ 2)
      ≤ D.E (fun z => L ^ 2 * (pwWeight π (z i) ^ 2 * (share G z i - π) ^ 2)) :=
        FiniteDesign.E_mono D hpt
    _ = L ^ 2 * (1 / (π * (1 - π)) * (π * (1 - π) / ((G.N i).card : ℝ))) := by
        rw [D.E_const_mul, hfac, E_pwWeight_sq π hπ0 hπ1 i,
          E_share_sub_sq π hπ0.le hπ1.le G i (hN i)]
    _ = L ^ 2 * (1 / ((G.N i).card : ℝ)) := by
        have h1 : (1 - π) ≠ 0 := by linarith
        have h2 : π ≠ 0 := hπ0.ne'
        congr 1
        field_simp

/-- **The variance bound behind consistency.** Under Bernoulli(`π`), if [`|fᵢ(w, π)| ≤ C`](hyp:hC),
[each `fᵢ(w, ·)` is `L`-Lipschitz at `π` on `[0, 1]`](hyp:hL) and [no unit is isolated](hyp:hN),
then [`Var(τ̂_HT) ≤ 2C²/(n π(1 − π)) + 2L² (1/n) ∑ᵢ 1/degᵢ`](goal). No cut-norm convergence is
needed. -/
theorem var_htPW_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U) (f : U → Bool → ℝ → ℝ)
    (C L : ℝ) (hC : ∀ i w, |f i w π| ≤ C)
    (hL : ∀ i w x, 0 ≤ x → x ≤ 1 → |f i w x - f i w π| ≤ L * |x - π|)
    (hN : ∀ i, (G.N i).Nonempty) :
    (bern U π hπ0.le hπ1.le).Var (htPW π (share G) f)
      ≤ 2 * (C ^ 2 / ((Fintype.card U : ℝ) * (π * (1 - π))))
        + 2 * (L ^ 2 * ((1 / (Fintype.card U : ℝ)) * ∑ i, 1 / ((G.N i).card : ℝ))) := by
  set D := bern U π hπ0.le hπ1.le with hD
  have hsplit : htPW π (share G) f = fun z =>
      (1 / (Fintype.card U : ℝ)) * ∑ i, pwWeight π (z i) * f i (z i) π
        + (1 / (Fintype.card U : ℝ)) *
            ∑ i, pwWeight π (z i) * (f i (z i) (share G z i) - f i (z i) π) :=
    funext fun z => htPW_split π (share G) f z
  rw [hsplit]
  refine (ExperimentLib.Statistics.DesignBased.Var_add_le D _ _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (var_htMain_le π hπ0 hπ1 f C hC) (by norm_num)
  · exact mul_le_mul_of_nonneg_left ((Statistics.DesignBased.Var_le_E_sq D _).trans
      (E_htRem_sq_le π hπ0 hπ1 G f L hL hN)) (by norm_num)

/-- With [minimum degree at least `δ ≥ 1`](hyp:hδ,hδ1), `Var(τ̂_HT) ≤ (2C²/(π(1 − π)) + 2L²)/δ`
(as `n > δ`). -/
theorem var_htPW_le_minDeg (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (f : U → Bool → ℝ → ℝ) (C L : ℝ) (hC : ∀ i w, |f i w π| ≤ C)
    (hL : ∀ i w x, 0 ≤ x → x ≤ 1 → |f i w x - f i w π| ≤ L * |x - π|)
    (δ : ℕ) (hδ1 : 1 ≤ δ) (hδ : ∀ i, δ ≤ (G.N i).card) :
    (bern U π hπ0.le hπ1.le).Var (htPW π (share G) f)
      ≤ (2 * C ^ 2 / (π * (1 - π)) + 2 * L ^ 2) / δ := by
  have hN : ∀ i, (G.N i).Nonempty := fun i =>
    Finset.card_pos.mp (lt_of_lt_of_le hδ1 (hδ i))
  have hδpos : (0 : ℝ) < δ := by exact_mod_cast hδ1
  have hpq : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  refine (var_htPW_le π hπ0 hπ1 G f C L hC hL hN).trans ?_
  set n : ℝ := (Fintype.card U : ℝ) with hn
  rcases isEmpty_or_nonempty U with hU | hU
  · have h0 : n = 0 := by simp [hn]
    simp only [h0, zero_mul, div_zero, mul_zero, add_zero]
    have : 0 ≤ 2 * C ^ 2 / (π * (1 - π)) + 2 * L ^ 2 := by positivity
    positivity
  · obtain ⟨i0⟩ := hU
    have hδn : (δ : ℝ) ≤ n := by
      have := (hδ i0).trans (Finset.card_le_univ (G.N i0))
      rw [hn]; exact_mod_cast this
    have hnpos : 0 < n := lt_of_lt_of_le hδpos hδn
    have h1 : C ^ 2 / (n * (π * (1 - π))) ≤ C ^ 2 / (π * (1 - π)) / δ := by
      rw [div_div, mul_comm (π * (1 - π))]
      exact div_le_div_of_nonneg_left (sq_nonneg C) (by positivity)
        (mul_le_mul_of_nonneg_right hδn hpq.le)
    have h2 : (1 / n) * ∑ i, 1 / ((G.N i).card : ℝ) ≤ 1 / δ := by
      have hs : ∑ i, 1 / ((G.N i).card : ℝ) ≤ ∑ _i : U, 1 / (δ : ℝ) :=
        Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le hδpos (by exact_mod_cast hδ i)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn] at hs
      calc (1 / n) * ∑ i, 1 / ((G.N i).card : ℝ) ≤ (1 / n) * (n * (1 / δ)) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 / δ := by field_simp
    calc 2 * (C ^ 2 / (n * (π * (1 - π)))) + 2 * (L ^ 2 * ((1 / n) * ∑ i, 1 / ((G.N i).card : ℝ)))
        ≤ 2 * (C ^ 2 / (π * (1 - π)) / δ) + 2 * (L ^ 2 * (1 / δ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
              (by norm_num))
      _ = (2 * C ^ 2 / (π * (1 - π)) + 2 * L ^ 2) / δ := by ring

/-- **Consistency of HT.** Along a sequence of populations with [Bernoulli(`π`)
assignment](hyp:hπ0,hπ1), [outcomes bounded by `C` at `π`](hyp:hC), [`L`-Lipschitz in the
share](hyp:hL), and [minimum degree `δₙ → ∞`](hyp:hδ,hδlim), [`P(|τ̂_HT − τ̄| ≥ ε) → 0` for every
`ε > 0`](goal) (Chebyshev with `var_htPW_le_minDeg` and `htPW_unbiased`). -/
theorem ht_consistent {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : ∀ n, Graph (U n))
    (f : ∀ n, U n → Bool → ℝ → ℝ) (C L : ℝ) (hC : ∀ n i w, |f n i w π| ≤ C)
    (hL : ∀ n i w x, 0 ≤ x → x ≤ 1 → |f n i w x - f n i w π| ≤ L * |x - π|)
    (δ : ℕ → ℕ) (hδ : ∀ n i, δ n ≤ ((G n).N i).card) (hδlim : Tendsto δ atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (bern (U n) π hπ0.le hπ1.le).Pr (fun z => ε ≤
        |htPW π (share (G n)) (f n) z - adePW (bern (U n) π hπ0.le hπ1.le) (share (G n)) (f n)|))
      atTop (𝓝 0) := by
  set K := 2 * C ^ 2 / (π * (1 - π)) + 2 * L ^ 2 with hK
  have hlim : Tendsto (fun n => K / (δ n : ℝ) / ε ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hδlim).inv_tendsto_atTop
    have := (h.const_mul K).div_const (ε ^ 2)
    simpa [div_eq_mul_inv] using this
  refine squeeze_zero' (Eventually.of_forall fun n => FiniteDesign.Pr_nonneg _ _) ?_ hlim
  filter_upwards [hδlim.eventually_ge_atTop 1] with n hn
  have hch := (bern (U n) π hπ0.le hπ1.le).chebyshev (htPW π (share (G n)) (f n)) hε
  rw [htPW_unbiased π hπ0 hπ1 (G n) (f n)] at hch
  refine hch.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact var_htPW_le_minDeg π hπ0 hπ1 (G n) (f n) C L (hC n) (hL n) (δ n) hn (hδ n)

/-! ### Hájek -/

omit [DecidableEq U] in
/-- `|P/S − P/a| ≤ C |a − S|/a` when [`|P| ≤ C S`](hyp:hP), [`S ≥ 0`](hyp:hS), [`C ≥ 0`](hyp:hC)
and [`a > 0`](hyp:ha) (with `P/0 = 0`). -/
lemma abs_div_sub_div_le (P S a C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C) (ha : 0 < a)
    (hP : |P| ≤ C * S) : |P / S - P / a| ≤ C * |a - S| / a := by
  rcases hS.eq_or_lt with h0 | hpos
  · subst h0
    have hP0 : P = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hP) (abs_nonneg _))
    subst hP0
    simp only [zero_div, sub_zero, abs_zero]
    positivity
  · rw [div_sub_div _ _ hpos.ne' ha.ne', abs_div, abs_of_pos (mul_pos hpos ha),
      div_le_div_iff₀ (mul_pos hpos ha) ha]
    have : P * a - S * P = P * (a - S) := by ring
    rw [this, abs_mul]
    calc |P| * |a - S| * a ≤ (C * S) * |a - S| * a := by gcongr
      _ = C * |a - S| * (S * a) := by ring

end ParkWager

end ExperimentLib
