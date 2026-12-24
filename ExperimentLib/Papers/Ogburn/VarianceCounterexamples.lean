/-
Ogburn et al., §3.4, §3.5 and the appendix: rates and variance estimation.

* `clique_rate_counterexample`: on disjoint cliques, where every `Kᵢ = K`, the mean of i.i.d.
  outcomes has variance `1/(4n)`, so its rate is `√n` and not the `√(n/K²)` that §3.4 gives for
  networks in which all units have the same degree.
* `plugIn_counterexample`: the plug-in variance of §3.5, which averages products of the estimated
  influence functions with `ψ̂` in place of `ψₙ`, on isolated units and tied pairs whose mean
  outcomes differ. `n·Var(ψ̂) = 1/64` while the plug-in value is at least `1/12` surely.
* `latent_farIndep`, `latent_pairs_counterexample`: under the joint form of (A3b), the variance of
  a sum of covariate summaries is `53/4` on a five-unit path, and the pairs within two hops, the
  only ones the appendix keeps, account for `47/4`.
-/
module

public import ExperimentLib.Papers.Ogburn.NetSEM
public import ExperimentLib.Papers.Ogburn.Dependence

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-- [A fair 0/1 coin has variance `1/4`](goal). -/
lemma Var_coin_bit : coin.Var bit = 1 / 4 := by
  rw [FiniteDesign.Var_eq]
  simp [FiniteDesign.E, coin, bit]
  norm_num

/-! ### §3.4: equal degrees do not give the rate `√(n/K²)` -/

section Clique

/-- [`m` disjoint cliques of `K` units each](goal). -/
def cliques (m K : ℕ) : Graph (Fin m × Fin K) where
  N i := univ.filter fun j => i.1 = j.1 ∧ i ≠ j
  symm i j := by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  irrefl i := by simp

/-- [Every unit has `Kᵢ = K`](goal). -/
lemma closedDeg_cliques (m K : ℕ) (i : Fin m × Fin K) : closedDeg (cliques m K) i = K := by
  have h : (cliques m K).cnbhd i = univ.image fun k : Fin K => (i.1, k) := by
    ext j
    simp only [Graph.cnbhd, cliques, mem_insert, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro (rfl | h)
      · exact ⟨j.2, rfl⟩
      · exact ⟨j.2, by rw [h.1]⟩
    · rintro ⟨k, rfl⟩
      by_cases h : (i.1, k) = i
      · exact Or.inl h
      · exact Or.inr ⟨rfl, fun e => h e.symm⟩
  rw [closedDeg, h, card_image_of_injective _ fun a b hab => (Prod.ext_iff.mp hab).2,
    card_univ, Fintype.card_fin]

/-- The [sample mean of i.i.d. fair binary outcomes](goal). It is the TMLE when `Yᵢ = ε_Y,i` and
every unit is treated both in the data and under the intervention. -/
noncomputable def coinMean (ι : Type*) [Fintype ι] (w : ι → Bool) : ℝ :=
  ∑ i, (1 / (Fintype.card ι : ℝ)) * bit (w i)

/-- [`Var(Ȳ) = 1/(4n)`](goal). -/
lemma Var_coinMean (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (prodDesign fun _ : ι => coin).Var (coinMean ι) = 1 / (4 * (Fintype.card ι : ℝ)) := by
  have h := FiniteDesign.Var_prod_linear_comb (fun _ : ι => coin)
    (fun _ => 1 / (Fintype.card ι : ℝ)) fun _ => bit
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine h.trans ?_
  rw [Finset.sum_congr rfl fun i _ => by rw [Var_coin_bit], Finset.sum_const, card_univ,
    nsmul_eq_mul]
  field_simp

/-- **Equal degrees do not give the rate `√(n/K²)`.** On [`K²` cliques of `K = k + 1`
units](hyp:cliques), so `n = K³`, with i.i.d. outcomes: [every `Kᵢ = K`; `K²/n → 0`; the variance of
`√(n/K²)(Ȳ − E Ȳ)` tends to zero; and that of `√n(Ȳ − E Ȳ)` is `1/4` for every `k`](goal). -/
theorem clique_rate_counterexample :
    (∀ k i, closedDeg (cliques ((k + 1) ^ 2) (k + 1)) i = k + 1) ∧
      Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 /
        (Fintype.card (Fin ((k + 1) ^ 2) × Fin (k + 1)) : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => (Fintype.card (Fin ((k + 1) ^ 2) × Fin (k + 1)) : ℝ)
        / ((k + 1 : ℕ) : ℝ) ^ 2 * (prodDesign fun _ => coin).Var
          (coinMean (Fin ((k + 1) ^ 2) × Fin (k + 1)))) atTop (𝓝 0) ∧
      ∀ k : ℕ, (Fintype.card (Fin ((k + 1) ^ 2) × Fin (k + 1)) : ℝ)
        * (prodDesign fun _ => coin).Var (coinMean (Fin ((k + 1) ^ 2) × Fin (k + 1))) = 1 / 4 := by
  have hcard : ∀ k : ℕ, (Fintype.card (Fin ((k + 1) ^ 2) × Fin (k + 1)) : ℝ)
      = ((k + 1 : ℕ) : ℝ) ^ 3 := by
    intro k
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hinf : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hpos : ∀ k : ℕ, (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := fun k => by positivity
  have hne : ∀ k : ℕ, Nonempty (Fin ((k + 1) ^ 2) × Fin (k + 1)) := fun k =>
    ⟨(⟨0, by positivity⟩, 0)⟩
  refine ⟨fun k i => closedDeg_cliques _ _ i, ?_, ?_, fun k => ?_⟩
  · have h1 : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 /
        (Fintype.card (Fin ((k + 1) ^ 2) × Fin (k + 1)) : ℝ)) = fun k => 1 / ((k + 1 : ℕ) : ℝ) := by
      funext k
      have := (hpos k).ne'
      rw [hcard]
      field_simp
    rw [h1]
    exact tendsto_const_nhds.div_atTop hinf
  · refine squeeze_zero (g := fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ))
      (fun k => mul_nonneg (by positivity) (FiniteDesign.Var_nonneg _ _)) (fun k => ?_)
      (tendsto_const_nhds.div_atTop hinf)
    have := hne k
    have hk := hpos k
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
    rw [Var_coinMean, hcard]
    have e : ((k + 1 : ℕ) : ℝ) ^ 3 / ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 3))
        = 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2) := by field_simp
    rw [e]
    exact one_div_le_one_div_of_le hk (by nlinarith)
  · have := hne k
    have hk := (hpos k).ne'
    rw [Var_coinMean, hcard]
    field_simp

end Clique

/-! ### §3.5: the plug-in variance with `ψ̂` for `ψₙ` -/

section PlugIn

variable {ι Ω 𝒱 𝒲 : Type*} [Fintype ι]

/-- The [estimated influence function of unit `i`](goal), the summand of eq. (5) at [working
nuisances and a value of `ψ`](hyp:m',H,ψ):
`f̂ᵢ = m'(V*ᵢ, Wᵢ) − ψ + H(Vᵢ, Wᵢ){Yᵢ − m'(Vᵢ, Wᵢ)}`. -/
def unitIF (Y : ι → Ω → ℝ) (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (m' H : 𝒱 → 𝒲 → ℝ) (ψ : ℝ)
    (i : ι) (ω : Ω) : ℝ :=
  m' (Vs i ω) (W i ω) - ψ + H (V i ω) (W i ω) * (Y i ω - m' (V i ω) (W i ω))

/-- The [plug-in variance of §3.5](goal): `(1/n²) ∑ᵢ ∑ⱼ f̂ᵢ f̂ⱼ` over pairs that share a tie or a
mutual contact, with `ψ̂` for `ψₙ`. -/
noncomputable def plugInVar [DecidableEq ι] (G : Graph ι) (Y : ι → Ω → ℝ) (V Vs : ι → Ω → 𝒱)
    (W : ι → Ω → 𝒲) (m' H : 𝒱 → 𝒲 → ℝ) (ψhat : Ω → ℝ) (ω : Ω) : ℝ :=
  1 / (Fintype.card ι : ℝ) ^ 2 * ∑ i, ∑ j ∈ G.ball 2 i,
    unitIF Y V Vs W m' H (ψhat ω) i ω * unitIF Y V Vs W m' H (ψhat ω) j ω

/-- The [units](goal): `2N` isolated units and `N` tied pairs. -/
abbrev PUnits (N : ℕ) := (Fin N × Bool) ⊕ (Fin N × Bool)

/-- The [network](goal): `inr (k, false)` and `inr (k, true)` are tied, nothing else is. -/
def pairsGraph (N : ℕ) : Graph (PUnits N) where
  N i := match i with
    | .inl _ => ∅
    | .inr p => {.inr (p.1, !p.2)}
  symm i j := by
    rcases i with a | ⟨k, b⟩ <;> rcases j with a' | ⟨k', b'⟩ <;> simp
    constructor <;> rintro ⟨rfl, rfl⟩ <;> simp
  irrefl i := by rcases i with a | ⟨k, b⟩ <;> simp

lemma ball_pairs_inl (N : ℕ) (a : Fin N × Bool) :
    (pairsGraph N).ball 2 (.inl a) = {.inl a} := by
  ext j
  simp [mem_ball_two_iff, Graph.cnbhd, pairsGraph]

lemma ball_pairs_inr (N : ℕ) (k : Fin N) (b : Bool) :
    (pairsGraph N).ball 2 (.inr (k, b)) = {.inr (k, b), .inr (k, !b)} := by
  ext j
  simp only [mem_ball_two_iff, Graph.cnbhd, pairsGraph, mem_insert, mem_singleton]
  constructor
  · rintro ⟨u, rfl | rfl, h⟩
    · simpa using h
    · simpa [or_comm] using h
  · intro h
    exact ⟨.inr (k, b), Or.inl rfl, by simpa using h⟩

/-- [Outcomes](goal) `Yᵢ = 3/4·1{Kᵢ = 2} + ε_Y,i/4`, with `ε_Y` i.i.d. fair coins: `Y ∈ [0, 1]`. -/
noncomputable def pY (N : ℕ) (i : PUnits N) (w : PUnits N → Bool) : ℝ :=
  (if i.isRight then 3 / 4 else 0) + 1 / 4 * bit (w i)

/-- [Everyone is treated](goal), in the data and under the intervention. -/
def pV (N : ℕ) (_ : PUnits N) (_ : PUnits N → Bool) : Unit := ()

/-- The [covariate summary](goal) `Wᵢ = 1{Kᵢ = 2}`; the paper allows the degree in `Cᵢ`. -/
def pW (N : ℕ) (i : PUnits N) (_ : PUnits N → Bool) : Bool := i.isRight

/-- The [estimator](goal) that solves `Dₙ = 0` for [any working regression `m'`](hyp:m'). The
weight `h̄*/h̄` is one, because `V* = V`. -/
noncomputable def pEst (N : ℕ) (m' : Unit → Bool → ℝ) (w : PUnits N → Bool) : ℝ :=
  1 / (Fintype.card (PUnits N) : ℝ) *
    ∑ i, unitIF (pY N) (pV N) (pV N) (pW N) m' (fun _ _ => 1) 0 i w

lemma pEst_eq (N : ℕ) (m' : Unit → Bool → ℝ) (w : PUnits N → Bool) :
    pEst N m' w = 1 / (Fintype.card (PUnits N) : ℝ) * ∑ i, pY N i w := by
  unfold pEst unitIF
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma card_PUnits (N : ℕ) : (Fintype.card (PUnits N) : ℝ) = 4 * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

/-- **The plug-in variance of §3.5 is inconsistent.** On [`2N` isolated units and `N` tied
pairs](hyp:pairsGraph) with [i.i.d. errors and mean outcomes `1/8` and `7/8`](hyp:pY), for every
`N ≥ 1` and [any fitted regression `m'`](hyp:m'), including the true one: [`n Var(ψ̂) = 1/64`, and
the plug-in variance satisfies `n V̂ ≥ 1/12` for every value of the data](goal). Unit terms centred
at `ψ̂` keep the differences between unit means, and products within a pair add them up. -/
theorem plugIn_counterexample (N : ℕ) (hN : 0 < N) (m' : Unit → Bool → ℝ) :
    (Fintype.card (PUnits N) : ℝ) * (prodDesign fun _ => coin).Var (pEst N m') = 1 / 64 ∧
      ∀ w, 1 / 12 ≤ (Fintype.card (PUnits N) : ℝ) * plugInVar (pairsGraph N) (pY N) (pV N) (pV N)
        (pW N) m' (fun _ _ => 1) (pEst N m') w := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : ∀ b, 0 ≤ bit b ∧ bit b ≤ 1 := fun b => by cases b <;> simp [bit]
  constructor
  · have hfun : pEst N m' = fun w => (∑ i : PUnits N,
        (1 / (Fintype.card (PUnits N) : ℝ)) * (fun b : Bool =>
          (if i.isRight then 3 / 4 else 0) + 1 / 4 * bit b) (w i)) := by
      funext w
      rw [pEst_eq, Finset.mul_sum]
      rfl
    have h := FiniteDesign.Var_prod_linear_comb (fun _ : PUnits N => coin)
      (fun _ => 1 / (Fintype.card (PUnits N) : ℝ))
      fun i b => (if i.isRight then 3 / 4 else 0) + 1 / 4 * bit b
    have hv : ∀ i : PUnits N, coin.Var (fun b =>
        (if i.isRight then (3 / 4 : ℝ) else 0) + 1 / 4 * bit b) = 1 / 64 := by
      intro i
      rw [FiniteDesign.Var_eq]
      cases i.isRight <;> simp [FiniteDesign.E, coin, bit] <;> norm_num
    rw [hfun, h, Finset.sum_congr rfl fun i _ => by rw [hv i], Finset.sum_const, card_univ,
      nsmul_eq_mul, card_PUnits]
    field_simp
  · intro w
    set t := pEst N m' w with ht
    have hu : ∀ i, unitIF (pY N) (pV N) (pV N) (pW N) m' (fun _ _ => 1) t i w = pY N i w - t := by
      intro i
      unfold unitIF pV
      ring
    have hsum : t * (4 * N) = ∑ a : Fin N × Bool, pY N (.inl a) w
        + ∑ a : Fin N × Bool, pY N (.inr a) w := by
      rw [ht, pEst_eq, card_PUnits, Fintype.sum_sum_type]
      field_simp
    have hl : ∀ a : Fin N × Bool, 0 ≤ pY N (.inl a) w ∧ pY N (.inl a) w ≤ 1 / 4 := by
      intro a
      have := hb (w (.inl a))
      simp only [pY, Sum.isRight_inl]
      constructor <;> norm_num <;> linarith
    have hr : ∀ a : Fin N × Bool, 3 / 4 ≤ pY N (.inr a) w ∧ pY N (.inr a) w ≤ 1 := by
      intro a
      have := hb (w (.inr a))
      simp only [pY, Sum.isRight_inr]
      constructor <;> norm_num <;> linarith
    have cst : ∀ c : ℝ, ∑ _a : Fin N × Bool, c = 2 * N * c := by
      intro c
      rw [Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast
      ring
    have s1 := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin N × Bool))) => (hl a).1
    have s2 := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin N × Bool))) => (hl a).2
    have s3 := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin N × Bool))) => (hr a).1
    have s4 := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin N × Bool))) => (hr a).2
    rw [cst] at s1 s2 s3 s4
    have t1 : 1 / 4 ≤ t := by nlinarith
    have t2 : t ≤ 3 / 4 := by nlinarith
    have key : (N : ℝ) / 3 ≤ ∑ i, ∑ j ∈ (pairsGraph N).ball 2 i,
        (pY N i w - t) * (pY N j w - t) := by
      rw [Fintype.sum_sum_type]
      have e1 : ∀ a : Fin N × Bool, (t - 1 / 4) ^ 2 ≤ ∑ j ∈ (pairsGraph N).ball 2 (.inl a),
          (pY N (.inl a) w - t) * (pY N j w - t) := by
        intro a
        rw [ball_pairs_inl, Finset.sum_singleton]
        nlinarith [hl a]
      have e2 : ∀ k : Fin N, 4 * (3 / 4 - t) ^ 2 ≤ ∑ b : Bool,
          ∑ j ∈ (pairsGraph N).ball 2 (.inr (k, b)),
            (pY N (.inr (k, b)) w - t) * (pY N j w - t) := by
        intro k
        have h1 := (hr (k, true)).1
        have h2 := (hr (k, false)).1
        simp only [ball_pairs_inr, Fintype.sum_bool]
        rw [Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
        simp only [Bool.not_true, Bool.not_false]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr t2),
          mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr t2),
          sq_nonneg (pY N (.inr (k, true)) w - 3 / 4 + (pY N (.inr (k, false)) w - 3 / 4))]
      have f1 := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin N × Bool))) => e1 a
      have f2 := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin N))) => e2 k
      rw [cst] at f1
      rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Fintype.sum_prod_type' (f := fun k b => ∑ j ∈ (pairsGraph N).ball 2 (.inr (k, b)),
            (pY N (.inr (k, b)) w - t) * (pY N j w - t))] at f2
      nlinarith [mul_nonneg hN'.le (sq_nonneg (t - 7 / 12))]
    unfold plugInVar
    simp only [← ht, hu]
    rw [card_PUnits]
    have e : (4 * (N : ℝ)) * (1 / (4 * N) ^ 2 * ∑ i, ∑ j ∈ (pairsGraph N).ball 2 i,
        (pY N i w - t) * (pY N j w - t)) = (∑ i, ∑ j ∈ (pairsGraph N).ball 2 i,
        (pY N i w - t) * (pY N j w - t)) / (4 * N) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith

end PlugIn

/-! ### The appendix: pairs within two hops are not enough under (A3b) -/

section LatentPairs

/-- [The latent law on the path satisfies the joint form of (A3b)](goal). -/
theorem latent_farIndep : FarIndep path5 coins5 latentC := by
  intro I J hIJ g h
  exact farIndep_of_idx path5 (fun _ => coin) latentIdx latentIdx_near I J hIJ
    (fun f => g fun k => bit (f k)) fun f => h fun k => bit (f k)

/-- The [coefficients of `Wᵢ` on the coins](goal). -/
noncomputable def latentCoef : Fin 5 → Fin 5 → ℝ :=
  ![![1, 1, 0, 0, 0], ![1, 1, 1, 0, 0], ![0, 2, 1, 0, 0], ![0, 1, 1, 0, 1], ![0, 1, 0, 0, 1]]

lemma latentW_eq (i : Fin 5) :
    latentW i = fun w => ∑ j ∈ univ, latentCoef i j * bit (w j) := by
  have hc : ∀ i : Fin 5, path5.cnbhd i = univ.filter fun j => j = i ∨ (i : ℕ) + 1 = j ∨
      (j : ℕ) + 1 = i := by decide
  funext w
  simp only [latentW, hc, Finset.sum_filter, latentC]
  fin_cases i <;> simp [Fin.sum_univ_five, latentIdx, latentCoef] <;> ring

lemma Cov_latentW (i k : Fin 5) :
    coins5.Cov (latentW i) (latentW k) = ∑ j, latentCoef i j * latentCoef k j / 4 := by
  rw [latentW_eq, latentW_eq, FiniteDesign.Cov_linear_comb]
  simp only [cov_bit_coins5]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [div_eq_mul_inv]

/-- **Pairs within two hops miss part of the variance under (A3b).** For [the covariate summaries
`Wᵢ` on the path with a shared latent trait](hyp:latentW), which satisfy the joint form of (A3b)
(`latent_farIndep`), [`Var(∑ Wᵢ) = 53/4`, while the covariances over the pairs that share a tie or
a mutual contact add up to `47/4`](goal). -/
theorem latent_pairs_counterexample :
    coins5.Var (fun w => ∑ i, latentW i w) = 53 / 4 ∧
      ∑ i, ∑ j ∈ path5.ball 2 i, coins5.Cov (latentW i) (latentW j) = 47 / 4 := by
  have hball : ∀ i : Fin 5, path5.ball 2 i = univ.filter fun j : Fin 5 =>
      (j : ℕ) ≤ i + 2 ∧ (i : ℕ) ≤ j + 2 := by decide
  constructor
  · rw [Statistics.DesignBased.Var_sum_eq_sum_Cov]
    simp only [Cov_latentW]
    simp [Fin.sum_univ_five, latentCoef]
    norm_num
  · simp only [Cov_latentW, hball, Finset.sum_filter]
    simp [Fin.sum_univ_five, latentCoef]
    norm_num

end LatentPairs

end Ogburn
end ExperimentLib
