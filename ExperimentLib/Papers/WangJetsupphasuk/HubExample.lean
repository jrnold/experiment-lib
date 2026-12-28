/-
Wang & Jetsupphasuk (arXiv:2106.15074v5): the hub design, which satisfies the paper's assumptions
and contradicts Theorems 1 and 2 (`HubLimit.lean`). See
`docs/notes/wang-jetsupphasuk-proof-check.md`.

Two periods, one hub (`none`), and `n` pairs (`some (r, s)`); `N = 2n + 1`. All first-period
treatments and the hub's second one are fair coins. A pair member's confounder is
`L^{(2)} = A_hub^{(1)}`, and its second-period propensity is `3/4` or `1/4` as `L^{(2)}` is `1` or
`0`. Its outcome is `1{A_i^{(2)} ≠ A_partner^{(2)}}`; the hub's is `1/2`.

* `condHub`, `hubDesign`: the law given the hub's first coin, and the mixture of the two laws.
* `hub_seqExchangeable`, `hub_positivity`, `hub_noAnticipation`, `hub_ani`, `hub_bounded`:
  Assumptions 1 to 5.
* `hub_stabW_some`, `hub_stabW_none`: the stabilized weights.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.Assumptions
public import Causalean.Experimentation.DesignBased.Designs.Coin
public import Causalean.Experimentation.DesignBased.ProductBlock

@[expose] public section

open scoped BigOperators Classical
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace WangJetsupphasuk

/-- The [units](goal): a hub `none` and `n` pairs. -/
abbrev HubUnit (n : ℕ) := Option (Fin n × Bool)

/-- The [joint treatment histories](goal) over two periods. -/
abbrev HubHist (n : ℕ) := HubUnit n → Fin 2 → Bool

variable {n : ℕ}

/-- The [probability that a unit is treated in a period](goal), given [the hub's first-period
treatment](hyp:b). -/
noncomputable def hubProb (b : Bool) : HubUnit n × Fin 2 → ℝ
  | (none, 0) => if b then 1 else 0
  | (none, 1) => 1 / 2
  | (some _, 0) => 1 / 2
  | (some _, 1) => if b then 3 / 4 else 1 / 4

lemma hubProb_nonneg (b : Bool) (x : HubUnit n × Fin 2) : 0 ≤ hubProb b x := by
  obtain ⟨_ | p, t⟩ := x <;> fin_cases t <;> cases b <;> norm_num [hubProb]

lemma hubProb_le_one (b : Bool) (x : HubUnit n × Fin 2) : hubProb b x ≤ 1 := by
  obtain ⟨_ | p, t⟩ := x <;> fin_cases t <;> cases b <;> norm_num [hubProb]

/-- The [coin of one unit in one period](goal), given the hub's first-period treatment. -/
noncomputable def hubCoin (b : Bool) (x : HubUnit n × Fin 2) : FiniteDesign Bool :=
  coinDesign (hubProb b x) (hubProb_nonneg b x) (hubProb_le_one b x)

/-- The [law of the joint history given the hub's first-period treatment](goal): independent
coins. -/
noncomputable def condHub (n : ℕ) (b : Bool) : FiniteDesign (HubHist n) :=
  (prodDesign (fun x : HubUnit n × Fin 2 => hubCoin b x)).map fun z k t => z (k, t)

/-- The [hub design](goal): the equal mixture of the two conditional laws, that is, the hub's
first-period treatment is a fair coin. -/
noncomputable def hubDesign (n : ℕ) : FiniteDesign (HubHist n) where
  p ω := ((condHub n true).p ω + (condHub n false).p ω) / 2
  p_nonneg ω := by
    have h1 := (condHub n true).p_nonneg ω
    have h2 := (condHub n false).p_nonneg ω
    linarith
  p_sum := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, FiniteDesign.p_sum, FiniteDesign.p_sum]
    norm_num

/-- The hub design's [expectation](goal) averages the two conditional expectations. -/
lemma hubDesign_E (f : HubHist n → ℝ) :
    (hubDesign n).E f = ((condHub n true).E f + (condHub n false).E f) / 2 := by
  unfold FiniteDesign.E hubDesign
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun ω _ => by ring

lemma condHub_E (b : Bool) (f : HubHist n → ℝ) :
    (condHub n b).E f = (prodDesign (fun x : HubUnit n × Fin 2 => hubCoin b x)).E
      (fun z => f fun k t => z (k, t)) := FiniteDesign.E_map _ _ _

/-- One coin is independent of any statistic that does not look at it. -/
lemma condHub_E_mul (b : Bool) (j : HubUnit n) (t : Fin 2) (g : HubHist n → ℝ) (h : Bool → ℝ)
    (hg : ∀ ω ω' : HubHist n, (∀ k s, (k, s) ≠ (j, t) → ω k s = ω' k s) → g ω = g ω') :
    (condHub n b).E (fun ω => g ω * h (ω j t))
      = (condHub n b).E g * (hubCoin b (j, t)).E h := by
  rw [condHub_E, condHub_E]
  refine (FiniteDesign.E_prod_block_mul (fun x : HubUnit n × Fin 2 => hubCoin b x)
    ({(j, t)}ᶜ : Finset (HubUnit n × Fin 2))
    (fun z => g fun k s => z (k, s)) (fun z => h (z (j, t))) ?_ ?_).trans ?_
  rotate_left 2
  · rw [FiniteDesign.E_prod_apply (fun x : HubUnit n × Fin 2 => hubCoin b x) (j, t) h]
  · intro w w' hw
    exact hg _ _ fun k s hks => hw (k, s) (by simpa using hks)
  · intro w w' hw
    exact congrArg h (hw (j, t) (by simp))

/-- The expectation of a function of one coin. -/
lemma condHub_E_apply (b : Bool) (j : HubUnit n) (t : Fin 2) (h : Bool → ℝ) :
    (condHub n b).E (fun ω => h (ω j t)) = (hubCoin b (j, t)).E h := by
  have := condHub_E_mul b j t (fun _ => 1) h (fun _ _ _ => rfl)
  simpa using this

/-- Given the hub's first treatment is `b`, it is `b`: statistics may be compared on that event. -/
lemma condHub_E_congr (b : Bool) {f f' : HubHist n → ℝ}
    (h : ∀ ω, ω none 0 = b → f ω = f' ω) : (condHub n b).E f = (condHub n b).E f' := by
  have hz : ∀ f : HubHist n → ℝ, (condHub n b).E f
      = (condHub n b).E (fun ω => if ω none 0 = b then f ω else 0) := by
    intro f
    unfold FiniteDesign.E
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω none 0 = b
    · simp [hω]
    · have h0 : (condHub n b).E (fun ω => if ω none 0 = b then (0 : ℝ) else 1) = 0 := by
        rw [condHub_E_apply b none 0 (fun c => if c = b then (0 : ℝ) else 1), hubCoin, coinDesign_E]
        cases b <;> simp [hubProb]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg
        ((condHub n b).p_nonneg w) (by split_ifs <;> norm_num))).1 h0 ω (Finset.mem_univ ω)
      simp only [hω, if_false, mul_one] at h1
      rw [h1]; simp
  rw [hz f, hz f']
  exact FiniteDesign.E_congr _ fun ω => by
    by_cases hω : ω none 0 = b
    · simp [hω, h ω hω]
    · simp [hω]

/-! ### Outcomes and confounders -/

/-- The [outcomes](goal): a pair member's is one when the pair's second-period treatments
differ; the hub's is `1/2`. -/
noncomputable def hubY : HubUnit n → HubHist n → ℝ
  | none, _ => 1 / 2
  | some (r, s), ω => if ω (some (r, s)) 1 = ω (some (r, !s)) 1 then 0 else 1

/-- The [confounders](goal): `L^{(2)} = A_hub^{(1)}` for pair members, and no information
otherwise. -/
def hubL : HubUnit n → Fin 2 → HubHist n → Bool
  | some _, 1, ω => ω none 0
  | _, _, _ => false

/-- The [conditional probability of a treatment value](goal) in the hub design, as a function of
the unit's own observed past. -/
noncomputable def hubKernel (j : HubUnit n) (t : Fin 2) (z : Bool)
    (v : ({s : Fin 2 // s < t} → Bool) × ({s : Fin 2 // s ≤ t} → Bool)) : ℝ :=
  match j with
  | none => 1 / 2
  | some _ => if t = 1 then (if z = v.2 ⟨t, le_rfl⟩ then 3 / 4 else 1 / 4) else 1 / 2

lemma hubCoin_ind (b : Bool) (x : HubUnit n × Fin 2) (z : Bool) :
    (hubCoin b x).E (fun c => pInd (c = z))
      = if z then hubProb b x else 1 - hubProb b x := by
  rw [hubCoin, coinDesign_E]
  cases z <;> simp [pInd]

/-- Outside the hub's first coin, the conditional law of a treatment given any statistic that
does not look at it is the kernel. -/
lemma hub_kernel_step (j : HubUnit n) (t : Fin 2) (hjt : (j, t) ≠ (none, 0)) (z : Bool)
    (g : HubHist n → ℝ)
    (hg : ∀ ω ω' : HubHist n, (∀ k s, (k, s) ≠ (j, t) → ω k s = ω' k s) → g ω = g ω') :
    (hubDesign n).E (fun ω => g ω * pInd (ω j t = z))
      = (hubDesign n).E (fun ω => g ω * hubKernel j t z (obsPast hubL j t ω)) := by
  have hb : ∀ b, (condHub n b).E (fun ω => g ω * pInd (ω j t = z))
      = (condHub n b).E (fun ω => g ω * hubKernel j t z (obsPast hubL j t ω)) := by
    intro b
    rw [condHub_E_mul b j t g (fun c => pInd (c = z)) hg, hubCoin_ind,
      ← FiniteDesign.E_mul_const]
    refine condHub_E_congr b fun ω hω => ?_
    congr 1
    obtain _ | p := j
    · have ht : t = 1 := by
        fin_cases t
        · exact absurd rfl hjt
        · rfl
      subst ht
      cases z <;> norm_num [hubProb, hubKernel]
    · fin_cases t
      · cases z <;> norm_num [hubProb, hubKernel]
      · cases z <;> cases b <;> norm_num [hubProb, hubKernel, obsPast, hubL, hω]
  rw [hubDesign_E, hubDesign_E, hb, hb]

/-- Two pair members' second-period coins, given the hub's first treatment. -/
lemma condHub_E_pair (b : Bool) (r : Fin n) (s : Bool) (f : Bool → Bool → ℝ) :
    (condHub n b).E (fun ω => f (ω (some (r, s)) 1) (ω (some (r, !s)) 1))
      = (hubCoin (n := n) b (some (r, s), 1)).E (fun u =>
        (hubCoin (n := n) b (some (r, !s), 1)).E (fun v => f u v)) := by
  have hne : (some (r, s) : HubUnit n) ≠ some (r, !s) := by cases s <;> simp
  have hsplit : ∀ ω : HubHist n, f (ω (some (r, s)) 1) (ω (some (r, !s)) 1)
      = ∑ u : Bool, f u (ω (some (r, !s)) 1) * pInd (ω (some (r, s)) 1 = u) := by
    intro ω; cases ω (some (r, s)) 1 <;> simp [pInd]
  rw [FiniteDesign.E_congr _ hsplit, FiniteDesign.E_sum]
  have hu : ∀ u : Bool, (condHub n b).E (fun ω => f u (ω (some (r, !s)) 1)
        * pInd (ω (some (r, s)) 1 = u))
      = (hubCoin (n := n) b (some (r, !s), 1)).E (f u)
        * (hubCoin (n := n) b (some (r, s), 1)).E (fun c => pInd (c = u)) := by
    intro u
    rw [condHub_E_mul b (some (r, s)) 1 (fun ω => f u (ω (some (r, !s)) 1))
      (fun c => pInd (c = u)), condHub_E_apply]
    intro ω ω' h
    rw [h _ _ (by simp only [ne_eq, Prod.mk.injEq, and_true]; exact Ne.symm hne)]
  simp only [hu, hubCoin_ind, Fintype.sum_bool]
  simp only [hubCoin, coinDesign_E]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

/-- The law of a pair's outcome does not depend on the hub's first treatment. -/
lemma condHub_E_hubY (i : HubUnit n) (a : Fin 2 → Bool) (F : ℝ → ℝ) (b : Bool) :
    (condHub n b).E (fun ω => F (hubY i (Function.update ω none a)))
      = (condHub n true).E (fun ω => F (hubY i (Function.update ω none a))) := by
  obtain _ | ⟨r, s⟩ := i
  · simp [hubY]
  · have h : ∀ b, (condHub n b).E (fun ω => F (hubY (some (r, s)) (Function.update ω none a)))
        = 3 / 8 * F 1 + 5 / 8 * F 0 := by
      intro b
      have h1 := condHub_E_pair b r s (fun u v => F (if u = v then 0 else 1))
      have h2 : ∀ ω : HubHist n, F (hubY (some (r, s)) (Function.update ω none a))
          = F (if ω (some (r, s)) 1 = ω (some (r, !s)) 1 then 0 else 1) := by
        intro ω
        simp [hubY]
      rw [FiniteDesign.E_congr _ h2, h1]
      simp only [hubCoin, coinDesign_E]
      cases b <;> simp [hubProb] <;> ring
    rw [h, h]

lemma hub_obsPast_const (ω ω' : HubHist n) :
    obsPast hubL (none : HubUnit n) 0 ω = obsPast hubL none 0 ω' :=
  Prod.ext (funext fun s => absurd s.2 (by simp)) (funext fun s => by simp [obsPast, hubL])

/-- A unit's observed past does not involve its current treatment. -/
lemma hub_obsPast_congr {j : HubUnit n} {t : Fin 2} {ω ω' : HubHist n}
    (hjt : (j, t) ≠ (none, 0)) (h : ∀ k s, (k, s) ≠ (j, t) → ω k s = ω' k s) :
    obsPast hubL j t ω = obsPast hubL j t ω' := by
  refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
  · exact h j s fun h' => (ne_of_lt s.2) (congrArg Prod.snd h')
  · obtain ⟨s, hs⟩ := s
    obtain _ | p := j
    · simp [obsPast, hubL]
    · fin_cases s
      · simp [obsPast, hubL]
      · exact h none 0 (by simp)

/-- **The hub design satisfies Assumption 1**, as displayed. -/
theorem hub_seqExchangeable (n : ℕ) : SeqExchangeable (hubDesign n) hubL hubY := by
  intro i j t a
  refine condIndep_of_kernel _ _ _ _ (hubKernel j t) fun G z v => ?_
  by_cases hjt : (j, t) = (none, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjt
    -- the hub's first coin: the potential values have the same law given either value
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ ω : HubHist n, pInd (obsPast hubL none 0 ω = v) = c :=
      ⟨pInd (obsPast hubL (none : HubUnit n) 0 (fun _ _ => false) = v), fun ω => by
        rw [hub_obsPast_const ω]⟩
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ ω : HubHist n, G (hubY i (Function.update ω none a),
        if h : (0 : Fin 2).val + 1 < 2 then
          some (hubL i ⟨(0 : Fin 2).val + 1, h⟩ (Function.update ω none a)) else none)
        = F (hubY i (Function.update ω none a)) :=
      ⟨fun y => G (y, some (hubL i 1 (Function.update (fun _ _ => false) none a))), fun ω => by
        obtain _ | p := i <;> simp [hubL]⟩
    have e1 : ∀ b, (condHub n b).E (fun ω => F (hubY i (Function.update ω none a)) * c
        * pInd (ω none 0 = z))
        = (condHub n true).E (fun ω => F (hubY i (Function.update ω none a))) * c
          * pInd (b = z) := by
      intro b
      rw [condHub_E_congr b (f' := fun ω => F (hubY i (Function.update ω none a)) * c
          * pInd (b = z)) (fun ω hω => by rw [hω]),
        FiniteDesign.E_mul_const, FiniteDesign.E_mul_const, condHub_E_hubY]
    simp only [hF, hc]
    rw [hubDesign_E, hubDesign_E, e1, e1, FiniteDesign.E_mul_const, FiniteDesign.E_mul_const,
      condHub_E_hubY i a F false]
    cases z <;> simp [hubKernel, pInd] <;> ring
  · -- every other coin is independent of the rest given its own past
    have hup : ∀ ω ω' : HubHist n, (∀ k s, (k, s) ≠ (j, t) → ω k s = ω' k s) →
        Function.update ω j a = Function.update ω' j a := by
      intro ω ω' h
      funext k s
      by_cases hk : k = j
      · subst hk; simp
      · simp only [Function.update_of_ne hk]
        exact h k s fun h' => hk (congrArg Prod.fst h')
    have hstep := hub_kernel_step j t hjt z (fun ω => G (hubY i (Function.update ω j a),
        if h : t.val + 1 < 2 then some (hubL i ⟨t.val + 1, h⟩ (Function.update ω j a)) else none)
        * pInd (obsPast hubL j t ω = v))
      (fun ω ω' h => by rw [hup ω ω' h, hub_obsPast_congr hjt h])
    refine hstep.trans ?_
    rw [← FiniteDesign.E_const_mul]
    refine FiniteDesign.E_congr _ fun ω => ?_
    by_cases h2 : obsPast hubL j t ω = v
    · rw [h2]; ring
    · rw [pInd_not h2]; ring

/-! ### Propensities and weights -/

/-- [On the support, the conditional probability of a treatment value given the unit's observed
past is `hubKernel`](goal). -/
theorem hub_condP (j : HubUnit n) (t : Fin 2) (z : Bool) {ω : HubHist n}
    (hp : (hubDesign n).p ω ≠ 0) :
    condP (hubDesign n) (fun w => w j t) z (obsPast hubL j t) ω
      = hubKernel j t z (obsPast hubL j t ω) := by
  refine condP_eq_of_kernel _ _ _ (hubKernel j t) (fun z v => ?_) z hp
  by_cases hjt : (j, t) = (none, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjt
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ ω : HubHist n, pInd (obsPast hubL none 0 ω = v) = c :=
      ⟨pInd (obsPast hubL (none : HubUnit n) 0 (fun _ _ => false) = v), fun ω => by
        rw [hub_obsPast_const ω]⟩
    simp only [hc, FiniteDesign.E_const]
    rw [FiniteDesign.E_const_mul, hubDesign_E, condHub_E_apply true none 0 (fun c => pInd (c = z)),
      condHub_E_apply false none 0 (fun c => pInd (c = z)), hubCoin_ind, hubCoin_ind]
    cases z <;> simp [hubProb, hubKernel] <;> ring
  · have hstep := hub_kernel_step j t hjt z (fun ω => pInd (obsPast hubL j t ω = v))
      (fun ω ω' h => by rw [hub_obsPast_congr hjt h])
    refine hstep.trans ?_
    rw [← FiniteDesign.E_const_mul]
    refine FiniteDesign.E_congr _ fun ω => ?_
    by_cases h2 : obsPast hubL j t ω = v
    · rw [h2]; ring
    · rw [pInd_not h2]; ring

/-- **Assumption 2** holds with `η = 1/4`. -/
theorem hub_positivity (n : ℕ) : PositivityWith (hubDesign n) hubL (1 / 4) := by
  intro j t ω hp
  rw [hub_condP j t true hp]
  unfold hubKernel
  obtain _ | p := j
  · norm_num
  · simp only
    split_ifs <;> norm_num

/-- **Assumption 3** holds. -/
theorem hub_noAnticipation (n : ℕ) : NoAnticipation (hubL (n := n)) := by
  intro i t ω ω' h
  obtain _ | p := i
  · simp [hubL]
  · fin_cases t
    · simp [hubL]
    · exact h none 0 (by simp)

/-- The [proximity metric](goal): partners are at proximity 1 and all other units at proximity
`N = 2n + 1`. -/
def hubDist (n : ℕ) (i j : HubUnit n) : ℕ :=
  if i = j then 0 else if i.map Prod.fst = j.map Prod.fst then 1 else 2 * n + 1

/-- **Assumption 4** holds with `θ_0 = 1` and `θ_p = 0` for `p ≥ 1`. -/
theorem hub_ani (n : ℕ) :
    ANI (hubDesign n) hubY (hubDist n) (fun p => if p = 0 then 1 else 0) := by
  intro i p
  have hb : ∀ ω ω' : HubHist n,
      |hubY i ω - hubY i (fun k => if hubDist n i k ≤ p then ω k else ω' k)|
        ≤ if p = 0 then 1 else 0 := by
    intro ω ω'
    obtain _ | ⟨r, s⟩ := i
    · simp only [hubY, sub_self, abs_zero]; split_ifs <;> norm_num
    · by_cases hp : p = 0
      · simp only [hubY, hp, if_true]; split_ifs <;> norm_num
      · have h1 : hubDist n (some (r, s)) (some (r, s)) ≤ p := by simp [hubDist]
        have h2 : hubDist n (some (r, s)) (some (r, !s)) ≤ p := by
          have : hubDist n (some (r, s)) (some (r, !s)) ≤ 1 := by
            unfold hubDist; split_ifs <;> simp_all
          omega
        simp [hubY, h1, h2, hp]
  have hE : ∀ (X : HubHist n → ℝ) (c : ℝ), (∀ ω, X ω ≤ c) → (hubDesign n).E X ≤ c := by
    intro X c h
    calc (hubDesign n).E X ≤ (hubDesign n).E (fun _ => c) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (h ω) ((hubDesign n).p_nonneg ω)
      _ = c := FiniteDesign.E_const _ _
  exact hE _ _ fun ω => hE _ _ fun ω' => hb ω ω'

/-- **Assumption 5** holds with bound 1. -/
theorem hub_bounded (n : ℕ) : BoundedPO (hubY (n := n)) 1 := by
  intro i ω
  obtain _ | ⟨r, s⟩ := i
  · norm_num [hubY]
  · simp only [hubY]; split_ifs <;> norm_num

/-- The stabilizing numerators are all `1/2`. -/
lemma hub_marg (j : HubUnit n) (t : Fin 2) (z : Bool) {ω : HubHist n}
    (hp : (hubDesign n).p ω ≠ 0) :
    condP (hubDesign n) (fun w => w j t) z (fun w (s : {s : Fin 2 // s < t}) => w j s) ω
      = 1 / 2 := by
  refine condP_eq_of_kernel _ _ _ (fun _ _ => 1 / 2) (fun z v => ?_) z hp
  have hgen : ∀ b, (condHub n b).E (fun ω =>
        pInd ((fun s : {s : Fin 2 // s < t} => ω j s) = v) * pInd (ω j t = z))
      = (condHub n b).E (fun ω => pInd ((fun s : {s : Fin 2 // s < t} => ω j s) = v))
        * (if z then hubProb b (j, t) else 1 - hubProb b (j, t)) := by
    intro b
    rw [← hubCoin_ind]
    refine condHub_E_mul b j t (fun ω => pInd ((fun s : {s : Fin 2 // s < t} => ω j s) = v))
      (fun c => pInd (c = z)) fun ω ω' h => ?_
    have : (fun s : {s : Fin 2 // s < t} => ω j s) = fun s : {s : Fin 2 // s < t} => ω' j s :=
      funext fun s => h j s fun h' => (ne_of_lt s.2) (congrArg Prod.snd h')
    simp only [this]
  rw [hubDesign_E, hubDesign_E, hgen, hgen]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ b, (condHub n b).E
      (fun ω => pInd ((fun s : {s : Fin 2 // s < t} => ω j s) = v)) = c ∨ (j, t) = (none, 1) := by
    fin_cases t
    · refine ⟨pInd True, fun b => Or.inl ?_⟩
      rw [← FiniteDesign.E_const (condHub n b) (pInd True)]
      refine FiniteDesign.E_congr _ fun ω => ?_
      have : (fun s : {s : Fin 2 // s < (0 : Fin 2)} => ω j s) = v :=
        funext fun s => absurd s.2 (by simp)
      exact congrArg pInd (eq_true this)
    · obtain _ | p := j
      · exact ⟨0, fun b => Or.inr rfl⟩
      · refine ⟨1 / 2, fun b => Or.inl ?_⟩
        have h0 : ∀ ω : HubHist n, pInd ((fun s : {s : Fin 2 // s < (1 : Fin 2)} =>
            ω (some p) s) = v) = pInd (ω (some p) 0 = v ⟨0, by simp⟩) := by
          intro ω
          refine congrArg pInd (propext ⟨fun h => congrFun h ⟨0, by simp⟩,
            fun h => funext fun ⟨s, hs⟩ => ?_⟩)
          have hs0 : s = 0 := by
            have : s.val < 1 := hs
            exact Fin.ext (by simpa using this)
          subst hs0; exact h
        refine (FiniteDesign.E_congr _ h0).trans ?_
        rw [condHub_E_apply b (some p) 0 (fun c => pInd (c = v ⟨0, by simp⟩)), hubCoin_ind]
        cases v ⟨0, by simp⟩ <;> norm_num [hubProb]
  by_cases hjt : (j, t) = (none, 1)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjt
    cases z <;> simp [hubProb] <;> ring
  · have h1 := (hc true).resolve_right hjt
    have h2 := (hc false).resolve_right hjt
    rw [h1, h2]
    obtain _ | p := j <;> fin_cases t
    · cases z <;> simp [hubProb] <;> ring
    · exact absurd rfl hjt
    · cases z <;> simp [hubProb] <;> ring
    · cases z <;> simp [hubProb] <;> ring

/-- [A pair member's stabilized weight](goal) is `2/3` when its second treatment agrees with the
hub's first and `2` otherwise. -/
theorem hub_stabW_some (p : Fin n × Bool) {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0) :
    stabW (hubDesign n) hubL (some p) ω = if ω (some p) 1 = ω none 0 then 2 / 3 else 2 := by
  unfold stabW pscore
  simp only [Fin.prod_univ_two, hub_marg _ _ _ hp, hub_condP _ _ _ hp]
  simp only [hubKernel, obsPast, hubL]
  split_ifs <;> simp_all <;> norm_num

/-- [The hub's stabilized weight is one](goal). -/
theorem hub_stabW_none {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0) :
    stabW (hubDesign n) hubL none ω = 1 := by
  unfold stabW pscore
  simp only [Fin.prod_univ_two, hub_marg _ _ _ hp, hub_condP _ _ _ hp]
  norm_num [hubKernel]

end WangJetsupphasuk
end ExperimentLib
