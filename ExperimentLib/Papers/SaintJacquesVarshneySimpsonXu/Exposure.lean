module

public import ExperimentLib.Papers.SaintJacquesVarshneySimpsonXu.Setting
public import ExperimentLib.Papers.SaintJacquesVarshneySimpsonXu.Conservative

/-!
# Expected peer exposure under loss (§3.3)

[saintjacques2019egoclusters], §3.3: an ego whose cluster has loss rate `α` has expected treated
peer share `E(p_i) = (1 - α) + p α` when its alters are treated and `p α` when they are in
control, `p` being the platform's treatment probability.

The exact statement behind the display is a decomposition: in every realization,
`p_i = (1 - α) · coin + α · q`, where `q` is the treated share of the ego's lost alters and does
not depend on the ego's own coin (`peerShare_assign`, `lostShare_update_coin`). Taking
expectations gives `E(p_i) = (1 - α) · coin + α · E q` (`E_peerShare`). The display follows
when every lost alter is treated with probability `p` (`E_peerShare_of_prob`), but not in
general: a lost alter can be another cluster's ego, and Algorithm 1 treats every ego
(`expectedExposure_counterexample`).

The decomposition also turns the ego's outcome contrast into `armContrast` of
`Conservative.lean`, so the conservativeness conclusion holds for the actual target
(`egoContrast_mem_Icc`).

## Main definitions

* `peerShare g z i`: `p_i`, the share of `i`'s in-neighbours treated under `z`.
* `EgoClustering.lostShare z k`: the share of ego `k`'s lost alters treated under `z`.
* `EgoClustering.withCoin`: the assignment with ego `k`'s own coin set to `c`.

## Main results

* `EgoClustering.peerShare_assign`, `EgoClustering.E_peerShare`,
  `EgoClustering.E_peerShare_of_prob`, `EgoClustering.E_peerShare_symm`.
* `expectedExposure_counterexample`.
* `EgoClustering.egoContrast_eq_armContrast`, `EgoClustering.egoContrast_mem_Icc`.

## References

* [saintjacques2019egoclusters]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib Causalean.Experimentation.DesignBased

namespace SaintJacquesVarshneySimpsonXu

variable {U : Type*} [DecidableEq U]

/-- [The share `p_i` of unit `i`'s in-neighbours that are treated](goal) under
[assignment `z`](hyp:z) (§3.3). -/
noncomputable def peerShare (g : InNbhd U) (z : U → Bool) (i : U) : ℝ :=
  (g.tdeg z i : ℝ) / ((g.N i).card : ℝ)

namespace EgoClustering

variable {ι : Type*} [DecidableEq ι] {g : InNbhd U} (C : EgoClustering ι g)

/-- The [number of ego `k`'s lost alters treated](goal) under [assignment `z`](hyp:z). -/
def lostTreated (z : U → Bool) (k : ι) : ℕ := ((C.lostAlters k).filter (fun j => z j = true)).card

/-- The [share of ego `k`'s lost alters treated](goal) under [assignment `z`](hyp:z) (`0` when
there are none). -/
noncomputable def lostShare (z : U → Bool) (k : ι) : ℝ :=
  (C.lostTreated z k : ℝ) / ((C.lostAlters k).card : ℝ)

lemma lostShare_nonneg (z : U → Bool) (k : ι) : 0 ≤ C.lostShare z k := by
  unfold lostShare; positivity

lemma lostShare_le_one (z : U → Bool) (k : ι) : C.lostShare z k ≤ 1 := by
  unfold lostShare lostTreated
  rcases Nat.eq_zero_or_pos (C.lostAlters k).card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

/-- The treated count among the original alters splits into the cluster part and the lost
part, and under the ego-cluster assignment the cluster part is all or nothing. -/
lemma tdeg_assign (egoZ coin : ι → Bool) (rest : U → Bool) (k : ι) :
    (g.tdeg (C.assign egoZ coin rest) (C.ego k) : ℝ)
      = bit (coin k) * (C.clusterAlters k).card + C.lostTreated (C.assign egoZ coin rest) k := by
  set z := C.assign egoZ coin rest
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (g.N (C.ego k)).filter (fun j => z j = true)) (fun j => C.owner j = some k)
  have hcl : ((g.N (C.ego k)).filter (fun j => z j = true)).filter (fun j => C.owner j = some k)
      = if coin k then C.clusterAlters k else ∅ := by
    ext j
    simp only [Finset.mem_filter, clusterAlters]
    constructor
    · rintro ⟨⟨hj, hz⟩, ho⟩
      rw [show z j = coin k from C.assign_of_owner egoZ coin rest ho] at hz
      simp [hz, hj, ho]
    · intro h
      cases hc : coin k <;> simp [hc] at h
      exact ⟨⟨h.1, by rw [show z j = coin k from C.assign_of_owner egoZ coin rest h.2, hc]⟩, h.2⟩
  have hlo : ((g.N (C.ego k)).filter (fun j => z j = true)).filter
      (fun j => ¬ C.owner j = some k) = (C.lostAlters k).filter (fun j => z j = true) := by
    ext j; simp only [Finset.mem_filter, lostAlters]; tauto
  unfold InNbhd.tdeg lostTreated
  rw [← hsplit, hcl, hlo]
  cases coin k <;> simp

lemma decomp_real {b Cc L T N : ℝ} (hN : 0 < N) (hs : Cc + L = N) (hT : L = 0 → T = 0) :
    (b * Cc + T) / N = (1 - L / N) * b + L / N * (T / L) := by
  by_cases hL : L = 0
  · subst hL
    simp [hT rfl]
    have : Cc = N := by linarith
    subst this
    field_simp
  · have e1 : (1 : ℝ) - L / N = Cc / N := by
      field_simp
      linarith
    rw [e1]
    field_simp

/-- **Exposure decomposition.** For an ego with original alters, under the ego-cluster
assignment `p_i = (1 - α) · coin + α · q`, with `q` the treated share of its lost alters. -/
theorem peerShare_assign (egoZ coin : ι → Bool) (rest : U → Bool) (k : ι)
    (hN : (g.N (C.ego k)).Nonempty) :
    peerShare g (C.assign egoZ coin rest) (C.ego k)
      = (1 - C.lossRate k) * bit (coin k)
        + C.lossRate k * C.lostShare (C.assign egoZ coin rest) k := by
  have hNpos : (0 : ℝ) < (g.N (C.ego k)).card := by exact_mod_cast hN.card_pos
  have hsum : ((C.clusterAlters k).card : ℝ) + (C.lostAlters k).card = (g.N (C.ego k)).card := by
    exact_mod_cast C.card_cluster_add_lost k
  rw [peerShare, C.tdeg_assign, C.lossRate_eq k hN, lostShare]
  refine decomp_real hNpos (by linarith) fun hL => ?_
  have hL' : C.lostAlters k = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hL)
  simp [lostTreated, hL']

/-- [The assignment with ego `k`'s own coin set to `c`](goal), the others' coins and the rest
as given: conditioning on the ego's coin when coins are independent. -/
def withCoin (egoZ : ι → Bool) (coins : ι → Bool) (rest : U → Bool) (k : ι) (c : Bool) :
    U → Bool :=
  C.assign egoZ (Function.update coins k c) rest

/-- The lost alters' treated share does not depend on the ego's own coin. -/
lemma lostShare_withCoin (egoZ coins : ι → Bool) (rest : U → Bool) (k : ι) (c : Bool) :
    C.lostShare (C.withCoin egoZ coins rest k c) k = C.lostShare (C.assign egoZ coins rest) k := by
  unfold lostShare lostTreated
  congr 3
  refine Finset.filter_congr fun j hj => ?_
  have hjo : C.owner j ≠ some k := (Finset.mem_filter.mp hj).2
  unfold withCoin assign
  rcases C.egoOf j with _ | k'
  · rcases ho : C.owner j with _ | k''
    · rfl
    · have : k'' ≠ k := fun h => hjo (h ▸ ho)
      simp [Function.update_of_ne this]
  · rfl

variable {Ω : Type*} [Fintype Ω]

/-- **Expected exposure.** Under [a finite design `D`](hyp:D) for the other coins and the rest,
ego `k`'s expected treated peer share, given its own coin `c`, is
`(1 - α) · c + α · E q`. -/
theorem E_peerShare (D : FiniteDesign Ω) (egoZ : ι → Bool) (coins : Ω → ι → Bool)
    (rest : Ω → U → Bool) (k : ι) (c : Bool) (hN : (g.N (C.ego k)).Nonempty) :
    D.E (fun ω => peerShare g (C.withCoin egoZ (coins ω) (rest ω) k c) (C.ego k))
      = (1 - C.lossRate k) * bit c
        + C.lossRate k * D.E (fun ω => C.lostShare (C.assign egoZ (coins ω) (rest ω)) k) := by
  have h : ∀ ω, peerShare g (C.withCoin egoZ (coins ω) (rest ω) k c) (C.ego k)
      = (1 - C.lossRate k) * bit c
        + C.lossRate k * C.lostShare (C.assign egoZ (coins ω) (rest ω)) k := by
    intro ω
    rw [withCoin, C.peerShare_assign _ _ _ k hN, Function.update_self]
    rw [← withCoin, C.lostShare_withCoin]
  rw [D.E_congr h, E_affine]

/-- The expected treated share of the lost alters is the average of their treatment
probabilities. -/
lemma E_lostShare (D : FiniteDesign Ω) (z : Ω → U → Bool) (k : ι) :
    D.E (fun ω => C.lostShare (z ω) k)
      = (∑ j ∈ C.lostAlters k, D.Pr (fun ω => z ω j = true)) / ((C.lostAlters k).card : ℝ) := by
  have h : ∀ ω, C.lostShare (z ω) k = (1 / ((C.lostAlters k).card : ℝ)) *
      ∑ j ∈ C.lostAlters k, FiniteDesign.ind (fun ω => z ω j = true) ω := by
    intro ω
    rw [lostShare, lostTreated, Finset.natCast_card_filter]
    simp only [FiniteDesign.ind]
    ring
  rw [D.E_congr h, D.E_const_mul, D.E_sum]
  simp only [FiniteDesign.E_ind]
  ring

/-- **§3.3 displays, under their implicit hypothesis.** If every lost alter of ego `k` is
treated with probability `p`, the expected treated peer share is `(1 - α) + p α` when the ego's
coin is treatment and `p α` when it is control. -/
theorem E_peerShare_of_prob (D : FiniteDesign Ω) (egoZ : ι → Bool) (coins : Ω → ι → Bool)
    (rest : Ω → U → Bool) (k : ι) (c : Bool) (hN : (g.N (C.ego k)).Nonempty) (p : ℝ)
    (hp : ∀ j ∈ C.lostAlters k, D.Pr (fun ω => C.assign egoZ (coins ω) (rest ω) j = true) = p) :
    D.E (fun ω => peerShare g (C.withCoin egoZ (coins ω) (rest ω) k c) (C.ego k))
      = (1 - C.lossRate k) * bit c + p * C.lossRate k := by
  rw [C.E_peerShare D egoZ coins rest k c hN, C.E_lostShare D, Finset.sum_congr rfl hp,
    Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (C.lostAlters k).card with hL | hL
  · have : C.lossRate k = 0 := by rw [C.lossRate_eq k hN, hL]; simp
    simp [this]
  · have : ((C.lostAlters k).card : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp

/-- **Symmetry at `p = 1/2`.** Under the same hypothesis with `p = 1/2`, the two arms' expected
treated peer shares sum to one. -/
theorem E_peerShare_symm (D : FiniteDesign Ω) (egoZ : ι → Bool) (coins : Ω → ι → Bool)
    (rest : Ω → U → Bool) (k : ι) (hN : (g.N (C.ego k)).Nonempty)
    (hp : ∀ j ∈ C.lostAlters k,
      D.Pr (fun ω => C.assign egoZ (coins ω) (rest ω) j = true) = 1 / 2) :
    D.E (fun ω => peerShare g (C.withCoin egoZ (coins ω) (rest ω) k true) (C.ego k))
      + D.E (fun ω => peerShare g (C.withCoin egoZ (coins ω) (rest ω) k false) (C.ego k)) = 1 := by
  rw [C.E_peerShare_of_prob D egoZ coins rest k true hN _ hp,
    C.E_peerShare_of_prob D egoZ coins rest k false hN _ hp]
  simp; ring

/-- **The ego's outcome contrast is an arm contrast.** If ego `k`'s outcome when treated is
`f p_i` (the paper's `Y_i(1, p_i)`) and egos are treated (`egoZ k = true`), then the expected
difference between its outcomes with alters treated and in control is
`armContrast D f α q` with `q` the lost alters' treated share. -/
theorem egoContrast_eq_armContrast (D : FiniteDesign Ω) {μ : U → (U → Bool) → ℝ}
    {f : ℝ → ℝ} (egoZ : ι → Bool) (coins : Ω → ι → Bool) (rest : Ω → U → Bool) (k : ι)
    (hN : (g.N (C.ego k)).Nonempty) (hego : egoZ k = true)
    (hY : ∀ z : U → Bool, z (C.ego k) = true → μ (C.ego k) z = f (peerShare g z (C.ego k))) :
    D.E (fun ω => μ (C.ego k) (C.withCoin egoZ (coins ω) (rest ω) k true))
        - D.E (fun ω => μ (C.ego k) (C.withCoin egoZ (coins ω) (rest ω) k false))
      = armContrast D f (C.lossRate k)
          (fun ω => C.lostShare (C.assign egoZ (coins ω) (rest ω)) k) := by
  have h : ∀ c ω, μ (C.ego k) (C.withCoin egoZ (coins ω) (rest ω) k c)
      = f ((1 - C.lossRate k) * bit c
          + C.lossRate k * C.lostShare (C.assign egoZ (coins ω) (rest ω)) k) := by
    intro c ω
    rw [hY _ (by simp [withCoin, hego]), withCoin, C.peerShare_assign _ _ _ k hN,
      Function.update_self, ← withCoin, C.lostShare_withCoin]
  rw [D.E_congr (h true), D.E_congr (h false), armContrast]
  simp

/-- **Conservativeness in the design (§3.3, repaired).** Under the same model with
`f = Y_i(1, ·)` monotone, the expected outcome contrast of a treated ego between alters treated
and alters in control lies between `0` and the ideal effect (1), whatever the law of the lost
alters' treatments: lost alters that are other egos, or that sit in other experiments, are
allowed. -/
theorem egoContrast_mem_Icc (D : FiniteDesign Ω) {μ : U → (U → Bool) → ℝ}
    {f : ℝ → ℝ} (hf : Monotone f) (egoZ : ι → Bool) (coins : Ω → ι → Bool)
    (rest : Ω → U → Bool) (k : ι) (hN : (g.N (C.ego k)).Nonempty) (hego : egoZ k = true)
    (hY : ∀ z : U → Bool, z (C.ego k) = true → μ (C.ego k) z = f (peerShare g z (C.ego k))) :
    0 ≤ D.E (fun ω => μ (C.ego k) (C.withCoin egoZ (coins ω) (rest ω) k true))
        - D.E (fun ω => μ (C.ego k) (C.withCoin egoZ (coins ω) (rest ω) k false)) ∧
      D.E (fun ω => μ (C.ego k) (C.withCoin egoZ (coins ω) (rest ω) k true))
        - D.E (fun ω => μ (C.ego k) (C.withCoin egoZ (coins ω) (rest ω) k false))
        ≤ idealEffect f := by
  rw [C.egoContrast_eq_armContrast D egoZ coins rest k hN hego hY]
  exact armContrast_mem_Icc D hf (C.lossRate_nonneg k) (C.lossRate_le_one k) _
    (fun ω => C.lostShare_nonneg _ k) (fun ω => C.lostShare_le_one _ k)

end EgoClustering

/-! ### The counterexample -/

/-- Four units: egos `0` and `1` are each other's peers; `2` is ego `0`'s other peer and `3`
ego `1`'s. -/
def exNet4 : InNbhd (Fin 4) :=
  ⟨![{1, 2}, {0, 3}, {0}, {1}], by decide⟩

/-- Two ego clusters: ego `0` with cluster alter `2`, ego `1` with cluster alter `3`. Each ego
loses the other ego, so both have loss rate `1/2`. -/
def exClust : EgoClustering (Fin 2) exNet4 where
  ego := ![0, 1]
  egoOf := ![some 0, some 1, none, none]
  owner := ![none, none, some 0, some 1]
  egoOf_ego := by decide
  ego_egoOf := by decide
  owner_not_ego := by decide
  owner_mem := by decide

/-- **§3.3's expected exposure fails when a lost alter is an ego.** Under Algorithm 1 (egos
always treated) with fair cluster coins, ego `0` has loss rate `1/2`, but its expected treated
peer share is `1` when its alters are treated and `1/2` when they are in control, not the
displayed `(1 - α) + p α = 3/4` and `p α = 1/4` for `p = 1/2`. -/
theorem expectedExposure_counterexample :
    exClust.lossRate 0 = 1 / 2 ∧
    fairCoin.E (fun ω => peerShare exNet4
        (exClust.withCoin (fun _ => true) (fun _ => ω) (fun _ => false) 0 true) 0) = 1 ∧
    fairCoin.E (fun ω => peerShare exNet4
        (exClust.withCoin (fun _ => true) (fun _ => ω) (fun _ => false) 0 false) 0) = 1 / 2 ∧
    (1 - exClust.lossRate 0) + (1 / 2) * exClust.lossRate 0 = 3 / 4 ∧
    (1 / 2) * exClust.lossRate 0 = 1 / 4 := by
  have hα : exClust.lossRate 0 = 1 / 2 := by
    have hc : (exClust.clusterAlters 0).card = 1 := by decide
    have hn : (exNet4.N (exClust.ego 0)).card = 2 := by decide
    simp only [EgoClustering.lossRate, lossRateOf, hc, hn]; norm_num
  have hcard : (exNet4.N 0).card = 2 := by decide
  have ht : ∀ ω : Bool, exNet4.tdeg
      (exClust.withCoin (fun _ => true) (fun _ => ω) (fun _ => false) 0 true) 0 = 2 := by decide
  have hf : ∀ ω : Bool, exNet4.tdeg
      (exClust.withCoin (fun _ => true) (fun _ => ω) (fun _ => false) 0 false) 0 = 1 := by decide
  refine ⟨hα, ?_, ?_, ?_, ?_⟩
  · simp only [peerShare, ht, hcard, fairCoin_E]; norm_num
  · simp only [peerShare, hf, hcard, fairCoin_E]; norm_num
  · rw [hα]; norm_num
  · rw [hα]; norm_num

end SaintJacquesVarshneySimpsonXu
